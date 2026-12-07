# Formalization of `arxiv-2402.13381`: *Tree Quasi-Separable Matrices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (zero `sorry`s, zero megatheorems or conditional
conjecture hypotheses) of the staged preprint `arXiv:2402.13381v2`
(`main.tex`: Nithin Govindarajan, Shivkumar Chandrasekaran, and Patrick Dewilde,
*Tree quasi-separable matrices: a simultaneous generalization of sequentially and hierarchically
semi-separable representations*; subsequently published in *SIAM Journal on Matrix Analysis and
Applications*, DOI: https://doi.org/10.1137/24m1682348). Lean declaration identifiers retain the
`TSS` prefix (`TSSGenerator`, `IsTSSWithRankProfile`, etc.) while faithfully formalizing the tree
quasi-separable (TQS) definitions, theorems, and algorithms of `arXiv:2402.13381v2`.

## Formalization Notes

Nithin Govindarajan, Shivkumar Chandrasekaran, and Patrick Dewilde, *Tree quasi-separable matrices:
a simultaneous generalization of sequentially and hierarchically semi-separable representations*
(`main.tex`, `arXiv:2402.13381v2`).

### 1. Lifted Sparse Matrix Adjacency-Graph Biconditional (`main.tex`, Section 6.2)

1. **Source location (`arXiv:2402.13381v2`)**: `main.tex`, Section 6.2, immediately following the
   sparse lifted linear system $\Xi \boldsymbol{\theta} = \boldsymbol{\beta}$, states informally
   that the adjacency graph of the matrix expression $\Xi \boldsymbol{\theta} = \boldsymbol{\beta}$
   coincides with $\mathbb{G}$, i.e., that $\Xi\{i, j\} \ne 0$ if and only if $(i, j) \in \mathbb{E}$.
2. **Note**:
   - **Diagonal blocks ($i = j$)**: In Section 3.1, $\mathbb{G} = (\mathbb{V}, \mathbb{E})$ is a
     simple connected acyclic graph, so $(i, i) \notin \mathbb{E}$; however, the diagonal block
     $\Xi\{i, i\}$ contains the identity blocks on incoming dart state spaces as well as
     $\mathrm{D}^i$, so $\Xi\{i, i\}$ is nonzero whenever $\mathrm{D}^i \ne 0$ or an incoming
     state dimension is positive.
   - **Off-diagonal blocks ($i \ne j$, converse direction)**: Even restricting to off-diagonal
     blocks $i \ne j$ with $(i, j) \in \mathbb{E}$, the block $\Xi\{i, j\}$ consists of
     $-\mathrm{Inp}^j_i$ and $-\mathrm{Trans}^j_{i, w}$ ($w \in \mathcal{N}(j) \setminus \{i\}$).
     Whenever a TQS matrix has a zero unit Hankel block along dart $(j, i)$ (for instance, the
     nonsingular identity matrix $\mathrm{T} = I$ realized on the 2-vertex path graph with
     $\mathrm{D}^k = I$ and zero $\mathrm{Inp}, \mathrm{Trans}, \mathrm{Out}$ operators),
     $(0, 1) \in \mathbb{E}$ holds while $\Xi\{0, 1\} = 0$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2402_13381.exists_tssGenerator_liftedMatrix_adj_block_eq_zero` in
   `Papers/arxiv_2402_13381/LinearSystems.lean` constructs an explicit generator `S` over `ℚ` on
   the connected acyclic graph `SimpleGraph.pathGraph 2` with `Fin 1` block sizes realizing the
   nonsingular identity matrix `S.toMatrix hG = 1` (`IsUnit (S.toMatrix hG)`) such that
   `(SimpleGraph.pathGraph 2).Adj 0 1 ∧ sigmaBlock S.liftedMatrix 0 1 = 0` and
   `¬ (SimpleGraph.pathGraph 2).Adj 0 0 ∧ sigmaBlock S.liftedMatrix 0 0 ≠ 0`.
4. **Formalized general and amended theorems (`Papers/arxiv_2402_13381/LinearSystems.lean`)**:
   - **Unconditional off-diagonal tree sparsity**
     (`Papers.arxiv_2402_13381.TSSGenerator.sigmaBlock_liftedMatrix_eq_zero_of_not_adj`):
     for every generator `S` and all $j \ne i$ with $\neg G.\mathrm{Adj}\;j\;i$,
     `sigmaBlock S.liftedMatrix j i = 0` (which suffices unconditionally for the chordal
     perfect-elimination zero fill-in theorems
     `Papers.arxiv_2402_13381.TSSGenerator.liftedMatrix_schurStep_eq_zero_of_isPerfectElimination`
     and `Papers.arxiv_2402_13381.TSSGenerator.liftedMatrix_schurUpdate_eq_zero_of_isTree`).
   - **Exact algebraic off-diagonal characterization**
     (`Papers.arxiv_2402_13381.TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff`):
     for $j \ne i$, `sigmaBlock S.liftedMatrix j i ≠ 0` if and only if `G.Adj i j` and either
     `S.inp ⟨(i, j), hadj⟩ ≠ 0` or some incoming `S.trans ⟨(i, j), hadj⟩ d_in _ ≠ 0`.
   - **Repaired off-diagonal adjacency biconditional**
     (`Papers.arxiv_2402_13381.TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff_adj`):
     whenever all unit Hankel blocks of `S.toMatrix hG` are nonzero
     (`∀ d : G.Dart, unitHankelBlock G (S.toMatrix hG) d ≠ 0`), for all $j \ne i$,
     `sigmaBlock S.liftedMatrix j i ≠ 0 ↔ G.Adj j i`.

## Source & Attribution

- **Title**: *Tree quasi-separable matrices: a simultaneous generalization of sequentially and hierarchically semi-separable representations*
- **Author(s)**: Nithin Govindarajan, Shivkumar Chandrasekaran, Patrick Dewilde
- **Copyright**: Copyright © 2025 Nithin Govindarajan, Shivkumar Chandrasekaran, Patrick Dewilde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13381 (`arXiv:2402.13381v2`); DOI: https://doi.org/10.1137/24m1682348; *SIAM Journal on Matrix Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2402.13381v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Library Infrastructure (`PaperLib`)

- `PaperLib.LinearAlgebra.Matrix.Nullity`: Subspace–quotient nullity isomorphism
  (`LinearEquiv.kerMkQCompDomRestrict`) and the Gustafson / Fiedler–Markham block nullity and
  complementary submatrix rank invariance theorems (`Matrix.IsUnit.rank_inv_sigmaSubmatrix_compl_eq`),
  powering TQS inversion rank preservation under standard Lean axioms.
- Reuses `PaperLib.Analysis.Matrix.BlockSparse`,
  `PaperLib.Combinatorics.SimpleGraph.TreeSplitting`,
  `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination`, and
  `PaperLib.LinearAlgebra.Matrix.BlockTriangularRank`.

## Paper Module Map (`namespace Papers.arxiv_2402_13381`)

All declarations in `Papers/arxiv_2402_13381/` live in `namespace Papers.arxiv_2402_13381` and
are re-exported by `Papers/arxiv_2402_13381.lean`.

| Module | Scope (`main.tex`, `arXiv:2402.13381v2`) | Key Results |
|:--- |:--- |:--- |
| `Defs.lean` | §§3.1–3.3, 4.1–4.2 definitions | Rooted tree levels/children/parents/siblings/leaves, border darts, `unitHankelFinset`, `sigmaSubmatrix`, `hankelBlock`, `unitHankelBlock`, `TSSGenerator`, walk operators, rooted spinner projections (`spinnerB`/`P`/`U`/`V`/`W`/`C`/`Q`), `IsTSSWithRankProfile` |
| `GIRS.lean` | §4.1 (Proposition 4.2, Eq. (4.1)) | `HasGIRS`, exact semiring border-cut factorization $\mathrm{T}\{\bar{\mathbb{A}}, \mathbb{A}\} = \Gamma \Phi \Psi$, additive border-dart rank bound, Proposition 4.2, unit-Hankel rank lower bound |
| `Construction.lean` | §4.2 (Theorem 4.4, Corollary 4.5), §§5.2–5.3 (Algorithm 1) | Unit-Hankel generator factorizations, topological TQS construction `constructTSSGenerator`, rooted upsweep/downsweep spinner identities, Universality & Minimality theorem, GIRS $\leftrightarrow$ bounded TQS rank-profile equivalence |
| `Algebra.lean` | §4.3 (Propositions 4.6–4.8), §1 & §4.1 motivation | Semiring/ring generator algebra (`zero`, `add`, `smul`, `neg`, `sub`, `transpose`), field-level Hankel rank bounds and TQS/GIRS closure under addition, multiplication, nonsingular inversion, and tree-sparse matrix inversion |
| `HSS.lean`, `HSSWalks.lean`, `HSSUnification.lean`, `HSSRankProfile.lean` | §§2.2–2.3, §3.4 (HSS matrices) | Binary cluster trees `HSSBinTree`, `HSSGenerator`, subtree walk decompositions, bidirectional equivalence between HSS matrices and binary-tree TQS matrices with empty internal nodes, `IsHSSWithRankProfile` equivalence, GIRS inheritance, 5-node rational witnesses |
| `Subcases.lean` | §§2.1, 2.3, §3.4 (SSS matrices) | `SSSGenerator` & path-graph TQS bidirectional equivalence, rooted spinner dictionary, `IsSSSWithRankProfile` equivalence, GIRS inheritance, 4-stage rational witnesses |
| `MatVec.lean` | §6.1 (Algorithm 2, fast matrix-vector product) | Tree chordality and perfect elimination orderings, unrooted state-space existence/uniqueness over arbitrary semirings, rooted spinner recurrences, three-stage level-by-level `fastMulVec` correctness |
| `LinearSystems.lean` | §6.2 (sparse lifted linear system) | Node-grouped sparse lifted system $\Xi \boldsymbol{\theta} = \boldsymbol{\beta}$, solution-set equivalence, $\det \Xi = \det \mathrm{T}$ & `IsUnit` equivalence, off-diagonal tree sparsity + Section 6.2 counterexample & unit-Hankel repair, chordal PEO zero fill-in |

## Typographic Normalizations in `arXiv:2402.13381v2`

Harmless typographic slips in `main.tex` are normalized directly in the definitions to match the
surrounding recurrences and algorithms (without requiring additional theorem hypotheses):
- **Section 2.1**: Causal state weights $\rho_{(i,i+1)}$ and anti-causal state weights
  $\rho_{(i+1,i)}$ vary independently (matching Definition 3.1), and $\mathrm{Q}^i_{i+1}$ is
  indexed over $i$ with $i + 1 < K$.
- **Section 3.1**: Because $i \in \mathcal{D}(i)$ holds by definition, a rooted leaf is defined by
  $\mathcal{C}(i) = \emptyset$ (`IsRootedLeaf`), proved equivalent to $\mathcal{D}(i) = \{i\}$
  (`isRootedLeaf_iff_sector_eq_singleton`).
- **Section 3.3**: $\mathrm{Trans}^k_{i,j}$ has dimensions $\rho_{(k,i)} \times \rho_{(j,k)}$, and
  $\mathrm{V}^k_{i,j}$ ranges over distinct children of $k$.
- **Section 4.2**: Following Section 4.1, the unit Hankel block induced by $\mathbb{H}_e$ is
  $\mathrm{T}\{\bar{\mathbb{H}}_e, \mathbb{H}_e\}$ (`unitHankelBlock`), and Corollary 4.5 (the
  GIRS converse) holds for every $c \in \mathbb{R}$ (`hasGIRS_iff_exists_isTSSWithRankProfile`).
- **Section 5.2**: In Algorithm 1 (the TQS construction algorithm), step 2(a) uses child count
  $\alpha$, step 2(c) extracts $\mathrm{B}^i_j = \mathrm{Z}_{(i,j)}^i$, and steps 3(a)–(c) expand
  around parent $j = \mathcal{P}(i)$ with incoming sibling darts $(v_t, j)$ and blocks indexed by
  $\bar{\mathcal{D}}(j)$, $\mathcal{D}(v_t)$, and $j$.
- **Section 6.1**: Bound-variable normalization
  $\mathrm{D}^j \boldsymbol{x}_i \mapsto \mathrm{D}^j \boldsymbol{x}_j$ (matching step 1 of
  Algorithm 2), $\mathrm{B}^j_i \mapsto \mathrm{C}^j_i$ in the output relation, and
  parent-to-child downward dart indexing $(j, i)$ in the downward sweep of Algorithm 2 (matching
  the tree state recurrence).
