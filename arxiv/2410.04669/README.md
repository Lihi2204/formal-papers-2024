# A Lift of Chromatic Symmetric Functions to $\textsf{NSym}$ (`arXiv:2410.04669`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancy identified while formalizing the compiled LaTeX body of John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$* (`main.tex`, `arXiv:2410.04669v1`).

---

### 1. Missing Total-Degree Equality Clause in Component Tie-Breaking (Section 3.1, Definition 3 and Remark 1, `main.tex`, lines 410–433)

* **Source statement (`arXiv:2410.04669v1`, Section 3.1, Definition 3 and Remark 1, `main.tex`, lines 410–433)**:
  For connected components $C_j^{S, D}$ and $C_k^{S, D}$ of the spanning subgraph $(V, S')$, Definition 3 states that $i_j \triangleright i_k$ if:
  1. $\mathrm{td}\, C_j^{S, D} > \mathrm{td}\, C_k^{S, D}$; or
  2. $\mathrm{td}\, C_j^{S, D} = \mathrm{td}\, C_k^{S, D}$ and $|C_j^{S, D}| > |C_k^{S, D}|$; or
  3. $|C_j^{S, D}| = |C_k^{S, D}|$ and $C_j^{S, D}$ is lexicographically strictly greater than $C_k^{S, D}$ according to $v_1 < v_2 < \cdots < v_{|V|}$.

  The immediately following Remark 1 (`main.tex`, lines 431–433) states that for any total order $>$, the reflexive closure $\unrhd^>$ is a total order.

* **Note**:
  Clause 3 omits the condition $\mathrm{td}\, C_j^{S, D} = \mathrm{td}\, C_k^{S, D}$ (whereas clause 2 explicitly includes it). Whenever two components $C_j^{S, D}$ and $C_k^{S, D}$ have equal cardinalities, distinct total degrees $\mathrm{td}\, C_j^{S, D} > \mathrm{td}\, C_k^{S, D}$, and opposite lexicographic order $C_k^{S, D} >_{\mathrm{lex}} C_j^{S, D}$, clause 1 gives $i_j \triangleright i_k$ while literal clause 3 simultaneously gives $i_k \triangleright i_j$. Consequently $\triangleright^>$ is neither asymmetric nor a strict order, and its reflexive closure $\unrhd^>$ fails antisymmetry and is not a total order.

* **Counterexample (`Papers/arxiv_2410_04669/Errata.lean`, `Papers/arxiv_2410_04669/ConstructionExamples.lean`)**:
  - `Papers.arxiv_2410_04669.errataFinTwoDigraph` is the finite, nonempty, loopless, connected oriented digraph on `Fin 2` ($0 < 1$) with the single directed arc $0 \to 1$ (`errataFinTwoDigraph_isLoopless`, `errataFinTwoDigraph_connected`). Taking the arc subset $S = \emptyset \subseteq E(D)$ produces the two singleton connected components $C_1 = \{0\}$ and $C_2 = \{1\}$ (`errataFinTwoDigraph_componentFinsets_empty`), satisfying $\mathrm{td}\{0\} = 1 > -1 = \mathrm{td}\{1\}$, $|\{0\}| = |\{1\}| = 1$, and $\{1\} >_{\mathrm{lex}} \{0\}$.
  - `Papers.arxiv_2410_04669.rawCompRel_errataFinTwo_asym_counterexample` proves both `rawCompRel errataFinTwoDigraph {0} {1}` (by clause 1) and `rawCompRel errataFinTwoDigraph {1} {0}` (by literal clause 3).
  - `Papers.arxiv_2410_04669.rawCompRel_errataFinTwo_not_strictOrder` proves `¬ IsStrictOrder (Finset (Fin 2)) (rawCompRel errataFinTwoDigraph)`.
  - `Papers.arxiv_2410_04669.rawCompLe_errataFinTwo_antisymm_counterexample` and `Papers.arxiv_2410_04669.rawCompLe_errataFinTwo_not_antisymm` prove `rawCompLe errataFinTwoDigraph {0} {1}`, `rawCompLe errataFinTwoDigraph {1} {0}`, `{0} ≠ {1}`, and `¬ Std.Antisymm (rawCompLe errataFinTwoDigraph)`.

* **Adjusted formulation (`Papers/arxiv_2410_04669/Errata.lean`, `Papers/arxiv_2410_04669/Defs.lean`, `Papers/arxiv_2410_04669/ChromaticNSym.lean`)**:
  - `Papers.arxiv_2410_04669.compRel` adds the missing equality $\mathrm{td}\, C_1 = \mathrm{td}\, C_2$ to clause 3, and `Papers.arxiv_2410_04669.instIsStrictTotalOrderCompRel` proves that `compRel D` is a genuine strict total order on vertex subsets for every finite digraph `D` and linear order on `V`.
  - `compLe` (the reflexive closure of `compRel`), `compLe_refl`, `compLe_trans`, `compLe_antisymm`, `compLe_total`, `alphaComp`, and `alphaComp_eq_of_linearOrder` establish well-definedness and label independence (Theorem 1) under the repaired order.

## Source & Attribution

- **Title**: *A lift of chromatic symmetric functions to $\textsf{NSym}$*
- **Author / Creator**: John M. Campbell
- **Preprint & Source**: `arXiv:2410.04669v1` (dated `2024-10-06`; `arXiv math.CO (2024)`; [https://arxiv.org/abs/2410.04669](https://arxiv.org/abs/2410.04669)), compiled source `main.tex` and license record `SOURCE_LICENSE.txt`
- **Copyright**: Copyright © 2024 John M. Campbell (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties under Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2410_04669.lean`, `Papers/arxiv_2410_04669/*.lean`, and supporting combinatorics modules in `PaperLib/Combinatorics/`) together with `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.
- **Lean Entrypoint**: [`Papers.arxiv_2410_04669`](Papers/arxiv_2410_04669/) (namespace `Papers.arxiv_2410_04669`)

## Scope

This formalization covers all formalizable mathematical content in `main.tex` (`arXiv:2410.04669v1`, Sections 1–3; lines 41–707) unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero axiomatized external pillars, and zero open-conjecture hypotheses.

- **Coefficient rings and $\mathbb{Q}$-algebras**: Construction and projection identities (`chromaticNSym`, `forgetToSym_chromaticNSym`) are proved over arbitrary commutative rings $R$; the Cho–van Willigenburg generating-set theorem (Theorem 3) and its noncommutative lift in $\mathrm{NSym}$ (Theorem 4) are proved over arbitrary commutative $\mathbb{Q}$-algebras $R$ (in particular any field of characteristic $0$, matching `main.tex:150`). Integral non-generation witnesses (`SymPowerSum.stableHsymm_two_notMem_adjoin_psum_int`, `NSym.HBasis_two_notMem_adjoin_PsiGen_int`) show why invertibility of positive integers is necessary.
- **Standing looplessness convention**: Following `main.tex:649-650` ("we let digraphs be without directed loops"), Theorem 2 (`forgetToSym_chromaticNSym`) and Theorem 4 (`chromaticNSymAlgEquiv`) assume `D.IsLoopless` (still allowing antiparallel pairs $(u, v)$ and $(v, u)$). Self-loops strictly break Theorem 2, witnessed by `not_forgetToSym_chromaticNSym_top_fin_one`.
- **Non-vacuity and concrete instantiations**: Theorem 4 is concretely instantiated on the family $\{\mathbf{S}_n\}_{n \in \mathbb{N}_+}$ of inwardly directed star digraphs both over $\mathbb{Q}$ (`inwardStarAlgEquiv`) and over an arbitrary characteristic-$0$ field `k` (`inwardStarAlgEquivField`), and all worked examples (Examples 1–8) are verified on concrete simple graphs and digraphs.
- **Section 4 (Conclusion, `main.tex:708-740`)**: Contains only open research questions and acknowledgments; no formal theorems are omitted.
- **Note**: One statement discrepancy in Definition 3 and Remark 1 (`main.tex:412-433`) is documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

### Supporting Combinatorics Infrastructure (`PaperLib.Combinatorics`)

| Module | Mathematical Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.SymmetricFunction.PowerSum` | Stable Newton identities in $\Lambda_R$ and power-sum algebra homomorphism `SymPowerSum.psumAlgHom` |
| `PaperLib.Combinatorics.SymmetricFunction.PowerSumGenerators` | Polynomial isomorphism `SymPowerSum.psumAlgEquiv`, triangular homogeneous generator theorem (`SymPowerSum.triangularGenAlgEquiv`), and $\mathbb{Z}$-sharpness witness |
| `PaperLib.Combinatorics.NoncommSymmetricFunction.PowerSum` | Forgetful homomorphism `NSym.forgetToSym`, power-sum generators `NSym.PsiGen` / basis `NSym.PsiBasis`, and telescoping Newton identity |
| `PaperLib.Combinatorics.NoncommSymmetricFunction.PowerSumBasis` | $\Psi$-basis of `NSym R`, free-algebra equivalence `NSym.freeAlgebraEquivPsi`, triangular generator theorem (`NSym.triangularGenAlgEquiv`), and $\mathbb{Z}$-sharpness witness |
| `PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.Basic` | Component partitions `SimpleGraph.componentPartition`, Stanley's chromatic symmetric function `SimpleGraph.chromaticSymm`, and power-sum expansion |
| `PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.ConnectedSpanning` | Multigraph deletion-contraction positivity (`1 ≤ (-1)^(|V|-1) * connectedSpanningSignedCount G`) and nonvanishing on connected finite graphs |
| `PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.GeneratingSets` | Cho–van Willigenburg generating-set theorem (`SimpleGraph.chromaticSymmAlgEquiv`) and star graph formula (`SimpleGraph.chromaticSymm_starGraph`) |
| `PaperLib.Combinatorics.Digraph.Basic` | Digraph converse, looplessness `Digraph.IsLoopless`, underlying simple graph `Digraph.toSimpleGraphInclusive`, out/indegrees, and the First Theorem of Digraph Theory (`Digraph.sum_outDegree_eq_sum_inDegree`) |

### Paper Modules (`Papers.arxiv_2410_04669`)

| Manuscript Location | Module | Key Declarations |
|:--- |:--- |:--- |
| §§1–2 & §3 intro (Eqs. (1)–(11), First Theorem of Digraph Theory) | `PaperLib` | `NSym.forgetToSym`, `NSym.PsiGen`, `NSym.PsiBasis`, `SimpleGraph.chromaticSymm`, `SimpleGraph.chromaticSymm_eq_sum_psumPart`, `Digraph.sum_outDegree_eq_sum_inDegree` |
| §3, Example 1 (Eq. (12)) | [`Papers/arxiv_2410_04669/CycleFourExample.lean`](Papers/arxiv_2410_04669/CycleFourExample.lean) | `partitionFour1111`, `partitionFour211`, `partitionFour22`, `partitionFour31`, `chromaticSymm_cycleGraph_four` |
| §3.1, Definition 1 | [`Papers/arxiv_2410_04669/Errata.lean`](Papers/arxiv_2410_04669/Errata.lean) | `subsetTotalDegree`, `subsetTotalDegree_univ` |
| §3.1, Definition 3 & Remark 1 (literal counterexample & repaired strict order) | [`Papers/arxiv_2410_04669/Errata.lean`](Papers/arxiv_2410_04669/Errata.lean) | `rawCompRel`, `rawCompLe`, `errataFinTwoDigraph`, `rawCompRel_errataFinTwo_asym_counterexample`, `rawCompRel_errataFinTwo_not_strictOrder`, `rawCompLe_errataFinTwo_antisymm_counterexample`, `rawCompLe_errataFinTwo_not_antisymm`, `compRel`, `instIsStrictTotalOrderCompRel` |
| §3.1, Definition 2 (Eqs. (13)–(14), spanning subgraphs & component tuple) | [`Papers/arxiv_2410_04669/Defs.lean`](Papers/arxiv_2410_04669/Defs.lean) | `undirEdgeOfArc`, `spanningSimpleGraph`, `arcFinset`, `componentFinsets`, `tupleCompLe`, `componentTuple` |
| §3.1, Remark 1 (repaired total-degree preorder) | [`Papers/arxiv_2410_04669/Defs.lean`](Papers/arxiv_2410_04669/Defs.lean) | `compLe`, `compLe_refl`, `compLe_trans`, `compLe_antisymm`, `compLe_total` |
| §3.1, Definition 3 (Eq. (15), induced composition $\alpha(S)$) | [`Papers/arxiv_2410_04669/ChromaticNSym.lean`](Papers/arxiv_2410_04669/ChromaticNSym.lean) | `alphaComp`, `insertionSort_componentTuple_eq_sort`, `map_val_alphaComp_perm_componentTuple` |
| §3.1, Theorem 1 (Eqs. (16)–(18), label invariance) | [`Papers/arxiv_2410_04669/ChromaticNSym.lean`](Papers/arxiv_2410_04669/ChromaticNSym.lean) | `alphaComp_eq_of_linearOrder`, `alpha` |
| §3.1, Definition 4 (Eq. (21)) | [`Papers/arxiv_2410_04669/ChromaticNSym.lean`](Papers/arxiv_2410_04669/ChromaticNSym.lean) | `chromaticNSym`, `isHomogeneous_chromaticNSym`, `map_chromaticNSym`, `iso_chromaticNSym_eq` |
| §3.1, Examples 2–5 (Eqs. (19)–(20) & component witness) | [`Papers/arxiv_2410_04669/ConstructionExamples.lean`](Papers/arxiv_2410_04669/ConstructionExamples.lean) | `errataFinTwoDigraph_componentFinsets_empty`, `ex2Digraph`, `ex2_lambda`, `ex2_td`, `ex3Digraph`, `ex3_componentTuple`, `ex4_alphaComp`, `ex5RelabelOrder`, `ex5_componentTuple`, `ex5_alphaComp` |
| Verified `Fin 4` evaluator for worked examples | [`Papers/arxiv_2410_04669/FiniteFourAlpha.lean`](Papers/arxiv_2410_04669/FiniteFourAlpha.lean) | `alphaList4`, `alphaComp_eq_alphaList4` |
| §3.2, Theorem 2 (Eqs. (23)–(24) & loop sharpness) | [`Papers/arxiv_2410_04669/Projection.lean`](Papers/arxiv_2410_04669/Projection.lean) | `forgetToSym_chromaticNSym`, `not_forgetToSym_chromaticNSym_top_fin_one` |
| §3.1, Example 6 (Eqs. (12), (22)) | [`Papers/arxiv_2410_04669/ProjectionExamples.lean`](Papers/arxiv_2410_04669/ProjectionExamples.lean) | `ex2Digraph_isLoopless`, `ex2_chromaticNSym`, `ex2_projection` |
| §3.2, Example 7 | [`Papers/arxiv_2410_04669/ProjectionExamples.lean`](Papers/arxiv_2410_04669/ProjectionExamples.lean) | `ex7Digraph`, `ex7_chromaticNSym`, `ex7_projection` |
| §3.3, Theorem 3 (Eq. (25)) | [`Papers/arxiv_2410_04669/GeneratingSets.lean`](Papers/arxiv_2410_04669/GeneratingSets.lean) | `cho_van_willigenburg_algEquiv`, `cho_van_willigenburg_algIndep`, `cho_van_willigenburg_adjoin` |
| §3.3, Theorem 4 (Eq. (26)) | [`Papers/arxiv_2410_04669/GeneratingSets.lean`](Papers/arxiv_2410_04669/GeneratingSets.lean) | `coeffPsi_singleton_chromaticNSym`, `chromaticNSymAlgEquiv`, `freeAlgebra_lift_injective_chromaticNSym`, `adjoin_range_chromaticNSym`, `inwardStarAlgEquiv`, `inwardStarAlgEquivField` |
| §3.3, Example 8 (Eq. (27)) | [`Papers/arxiv_2410_04669/GeneratingSets.lean`](Papers/arxiv_2410_04669/GeneratingSets.lean) | `inwardStarDigraph`, `chromaticNSym_inwardStarDigraph`, `inwardStar_projection`, `SimpleGraph.chromaticSymm_starGraph` |
| Umbrella export | [`Papers/arxiv_2410_04669.lean`](Papers/arxiv_2410_04669/) | Re-exports all paper modules under `Papers.arxiv_2410_04669` |

## Verification

Verified on Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2410_04669`
- `lake exe module-system Papers.arxiv_2410_04669`
