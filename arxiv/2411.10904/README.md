# Invariant Polydiagonal Subspaces of Matrices and Constraint Programming (`arXiv:2411.10904`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Neuberger, Nándor Sieben, and James W. Swift, *Invariant
Polydiagonal Subspaces of Matrices and Constraint Programming* (`arXiv:2411.10904`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two formalization notes were found in the compiled source and are documented with formalized
counterexamples and adjusted formulations in `## Formalization Notes`.

The following two mathematical inaccuracies were identified in the compiled source of
John M. Neuberger, Nándor Sieben, and James W. Swift, *Invariant Polydiagonal Subspaces of
Matrices and Constraint Programming* (`arXiv:2411.10904`, `poly.tex`).

### 1. Zero entry included in the literal definition of $K_c$ (Section 3, `poly.tex:313`)

- **Compiled statement (`poly.tex:312-327`)**: Section 3 defines the set of colors as
  $K_c := \{|c_i| : 1 \le i \le n\}$, defines the signed Kronecker delta $\delta_i(j)$ to be $1$
  when $i = j$, $-1$ when $i = -j$, and $0$ otherwise, and states in Proposition 3.12 (`prop:basis`)
  that $B_c = \{b^{(k)} \mid k \in K_c\}$ is a basis for $\Delta_{\mathcal{P}_c}$ of dimension
  $d = |K_c|$.
- **Issue**: Whenever a coloring vector $c$ has at least one zero entry ($c_i = 0$), the literal
  set $\{|c_i| : 1 \le i \le n\}$ contains $0$. For $k = 0$, the signed Kronecker delta gives
  $\delta_0(0) = 1$, so $b^{(0)}_i = 1 \neq 0$ at every index with $c_i = 0$; hence
  $b^{(0)} \notin \Delta_{\mathcal{P}_c}$, and $|\{|c_i| : 1 \le i \le n\}| = \dim(\Delta_{\mathcal{P}_c}) + 1$.
  Notably, Example 3.13 (`poly.tex:339-340`) itself writes $K_c = \{1, 2\}$ (excluding $0$) for
  $c = (1, 0, 1, 2, -2)$.
- **Formalized counterexample**: `Papers.arxiv_2411_10904.erratum_colorSetLiteral_zero_mem_and_not_mem_subspace`
  in `Papers/arxiv_2411_10904/PolydiagonalBasis.lean` exhibits $c = (1, 0, 1, 2, -2) \in \mathbb{Z}^5$
  (Example 3.13) satisfying `IsColoringVec c`, `0 ∈ colorSetLiteral c`, and
  `basisVec c 0 ∉ colorPolydiagonalSubspace c`.
- **Formalization**: Define $K_c := \{|c_i| : 1 \le i \le n,\; c_i \neq 0\}$ (`colorSet c`). Under
  this definition, $K_c = \{1, \ldots, |K_c|\}$, $B_c = \{b^{(k)} \mid k \in K_c\}$ is a basis of
  $\Delta_{\mathcal{P}_c}$, and $\dim(\Delta_{\mathcal{P}_c}) = |K_c|$ for all coloring vectors $c$
  (`colorSet_eq_Icc`, `polydiagonalBasis`, `finrank_colorPolydiagonalSubspace`).

### 2. Cardinality of the $M_c$-invariant subspace lattice in Example 7.3 (`poly.tex:831`)

- **Compiled statement (`poly.tex:831`)**: Example 7.3 (`exa:Bucky`) states that
  "The quotient digraph, the matrix $M_c$, and the lattice of the six $M_c$-invariant subspaces are
  shown in Figure~\ref{fig:QuotientDigraph}."
- **Issue**: There are **seven**, not six, $M_c$-invariant polydiagonal subspaces of $\mathbb{R}^6$,
  corresponding to the seven coloring vectors
  $(0,0,0,0,0,0)$, $(0,0,1,-1,1,0)$, $(1,-1,-1,-1,1,1)$, $(1,1,1,1,1,1)$, $(1,2,2,2,1,1)$,
  $(1,2,3,1,2,1)$, and $(1,2,3,4,5,6)$. Figure 5 (`fig:QuotientDigraph`, `poly.tex:755-761`)
  explicitly draws all seven nodes, and the subsequent sentences (`poly.tex:833-834`) correctly
  account for all seven subspaces as four AIS together with three fixed-point subspaces
  (the trivial subspace, the constant subspace, and $W$ itself).
- **Formalized counterexample & adjusted formulation**:
  `Papers.arxiv_2411_10904.buckyQuotient_invariant_iff` and
  `Papers.arxiv_2411_10904.erratum_buckyQuotient_count_seven_not_six` in
  `Papers/arxiv_2411_10904/BuckyballExample.lean` prove that the exact set of
  $M_c$-invariant polydiagonal coloring vectors has cardinality $7$ (and hence $\neq 6$).

## Source & Attribution

- **Title**: *Invariant Polydiagonal Subspaces of Matrices and Constraint Programming*
- **Author(s)**: John M. Neuberger, Nándor Sieben, James W. Swift
- **Copyright**: Copyright © 2024 John M. Neuberger, Nándor Sieben, James W. Swift (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10904 (`arXiv:2411.10904v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

Every mathematical definition, proposition, remark, structural theorem, and worked mathematical
example in Sections 2–7 and Appendices A–B of `poly.tex` is
formalized and verified under standard Lean axioms with zero `sorry`s:

- **Section 2 (Preliminaries)**: partial involutions, tagged partitions, polydiagonal subspaces
  $\Delta_{\mathcal{P}}$, synchrony vs. anti-synchrony subspaces, and graph adjacency and Laplacian
  matrices (`SimpleGraph.adjMatrix`, `SimpleGraph.lapMatrix`).
- **Section 3 (Coloring vectors)**: Definition 3.1 (`IsColoringVec`), precedence equivalence,
  Remark 3.2 (redundant finite domain bounds), Example 3.3, Proposition 3.4 (`IsColoringVecAlt`),
  Definition 3.5, Propositions 3.6–3.7 (bijections between coloring vectors, tagged partitions, and
  polydiagonal subspaces), Example 3.8, Proposition 3.9 (synchrony coloring vectors), Example 3.10,
  Proposition 3.11 (three-condition membership characterization), Proposition 3.12 (basis $B_c$,
  dimension $|K_c|$, polydiagonal basis matrix $D_c$, RREF of $D_c^T$, recovery $c = D_c \iota$,
  diagonal Gram matrix $D_c^T D_c$, pseudoinverse $D_c^+$), Example 3.13, and Remark 3.14 (evenly
  tagged partitions).
- **Section 4 (Invariant polydiagonal subspaces)**: Example 4.1 (equitable partitions),
  Proposition 4.2 ($M$-invariance via $w^{(k)} = M b^{(k)}$), Remark 4.3 ($k \in \{1, \ldots, n - 1\}$
  reduction and synchrony simplification), Remark 4.4 (coloring preorder and reverse-inclusion
  complete lattice of $M$-invariant polydiagonal subspaces), and Example 4.5 / Figure 1 (complete
  6-element classification, synchrony identification, and exact Hasse covering relations).
- **Sections 5–6 & Appendices A–B (CSP formulation)**: Figure 2 CSP equivalence (`SatisfiesCSP`),
  Appendix B CPMpy `IsColoringVecAlt` equivalence (`SatisfiesCPMpyCSP`), nonzero scalar scaling
  invariance and rational-to-integer matrix clearing, simultaneous invariance for families of
  matrices, zero-matrix specialization, and the Dowling-number cardinality theorem proving all ten
  Table 1 counts $p_1 = 2$ through $p_{10} = 16\,430\,176$.
- **Section 7 (Examples)**: signed automorphism group $\Gamma = \mathrm{Aut}(G) \times \mathbb{Z}^*$,
  point stabilizers $\mathrm{pStab}$, fixed-point subspaces $\mathrm{Fix}$, and anomalous invariant
  subspaces (AIS); Example 7.1 (Petersen graph $K(5, 2)$, $\mathrm{Aut}(G) \cong S_5$, $|\Gamma| =
  240$, and explicit synchrony, anti-synchrony, and AIS subspaces); Example 7.2 (path graph
  $P_{100}$: $\Gamma \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, complete 20-subspace algebraic
  classification, singleton $\Gamma$-orbits, exact 4 fixed-point subspaces and 16 AIS, and
  closed-form Laplacian cosine eigenvectors); and Example 7.3 (general quotient matrix theory
  $M_c = D_c^+ M D_c$, intertwining $M D_c = D_c M_c$, quotient digraph entry formula, polydiagonal
  subspace lattice order isomorphism, complete 7-element classification and trivial automorphism
  group for $M_c$ in Figure 5, explicit 60-vertex Buckyball graph $G = \mathrm{Cay}(A_5, \{a,
  a^{-1}, b\})$ with $\mathrm{Aut}(G) \cong A_5 \times \mathbb{Z}_2$, $D_{3d} \cong D_3 \times
  \mathbb{Z}_2$, $W = \mathrm{Fix}(D_{3d})$, $D_c^+ M D_c = M_c$, and the 4 AIS of Figure 6 plus 3
  fixed-point subspaces inside $W$).

Empirical solver runtime measurements (DOcplex / OR-Tools / Z3 / split-and-cir timings in
Tables 1–2), Python solver script execution (Appendices A–B), and solver-enumerated global subspace
totals on $C_n$ (Table 2), the 10-vertex Petersen graph (240 subspaces / 22 orbits / 147
anti-synchrony / 2 AIS orbits), and the full 60-vertex Buckyball graph (1,244 polydiagonal / 340
synchrony subspaces and 95 / 37 orbits from the 6.7-hour OR-Tools run) are computational benchmark
outputs rather than proved mathematical theorems and are not formalized as kernel enumerations.

## Module Structure

| Module | Content |
|---|---|
| `Papers/arxiv_2411_10904.lean` | Umbrella export module |
| `Papers/arxiv_2411_10904/Defs.lean` | Shared definitions for Sections 2–7 |
| `Papers/arxiv_2411_10904/ColoringVectors.lean` | Definition 3.1, Remark 3.2, Example 3.3, Proposition 3.4 |
| `Papers/arxiv_2411_10904/TaggedPartitions.lean` | Propositions 3.6–3.7, Example 3.8, Proposition 3.9, Example 3.10 |
| `Papers/arxiv_2411_10904/PolydiagonalBasis.lean` | Propositions 3.11–3.12, $D_c$, $D_c^+$, Example 3.13, Remark 3.14, Note 1 |
| `Papers/arxiv_2411_10904/InvariantPolydiagonal.lean` | Example 4.1, Prop 4.2, Rems 4.3–4.4, CSP/CPMpy equivalence, Dowling counts (Table 1) |
| `Papers/arxiv_2411_10904/QuotientAndExample45.lean` | Example 4.5 / Figure 1 and quotient matrix $M_c = D_c^+ M D_c$ lattice isomorphism |
| `Papers/arxiv_2411_10904/SignedAutExamples.lean` | $\Gamma = \mathrm{Aut}(G) \times \mathbb{Z}^*$, $\mathrm{pStab}$, $\mathrm{Fix}$, AIS, $P_{100}$ symmetries & eigenvectors |
| `Papers/arxiv_2411_10904/PathAndPetersenExamples.lean` | Complete $P_{100}$ 20-subspace classification & singleton orbits (Ex 7.2); Petersen graph (Ex 7.1) |
| `Papers/arxiv_2411_10904/BuckyballExample.lean` | $6 \times 6$ $M_c$ classification & Note 2; 60-vertex Buckyball $G$, $W$, $D_c^+ M D_c = M_c$, 4 AIS (Ex 7.3) |
