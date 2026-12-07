# On Exterior Powers of Reflection Representations, II

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hongsheng Hu, *"On exterior powers of reflection representations, II"* (`arXiv:2401.08215`, published in *Canadian Journal of Mathematics*, 2025).

## Formalization Notes

Notes on typographical or statement discrepancies observed while formalizing the compiled LaTeX source (`ext-powers-II.tex`, revision dated January 28, 2025, `arXiv:2401.08215`).

### 1. Inline Coxeter Presentation of Type $\widetilde{A}_n$ (Section 1.2, line 176)

- **Source location**: `ext-powers-II.tex`, Section 1.2 ("Motivation and application"), line 176 (`arXiv:2401.08215`, January 28, 2025 revision).
- **Printed text**:
  $$W = \langle s_0, s_1, \dots, s_n \mid s_i^2 = (s_i s_{i+1})^2 = e, \forall i = 0, 1, \dots, n \rangle$$
  (with $n + 1$ regarded as $0$, and "then the Coxeter graph is a cycle").
- **Observation**:
  For the affine Weyl group of type $\widetilde{A}_n$ ($n \ge 2$, where the Coxeter graph is an $(n + 1)$-cycle), adjacent generators satisfy the cubic braid relation $(s_i s_{i+1})^3 = e$, while non-adjacent distinct generators commute via $(s_i s_j)^2 = e$. Under the explicit action formulas for the $(n + 1)$-dimensional representation $V_x$ given immediately afterward on lines 181–185 ($s_i \alpha_i = -\alpha_i$ and $s_0 \alpha_1 = s_1 \alpha_0 = \alpha_0 + \alpha_1$ for $n \ge 2$), one computes
  $$(s_0 s_1)(\alpha_0) = s_0(\alpha_0 + \alpha_1) = -\alpha_0 + (\alpha_0 + \alpha_1) = \alpha_1,$$
  $$(s_0 s_1)^2(\alpha_0) = s_0(s_1(\alpha_1)) = s_0(-\alpha_1) = -\alpha_0 - \alpha_1 \ne \alpha_0,$$
  whereas $(s_0 s_1)^3 = \mathrm{id}_{V_x}$. Thus $(s_0 s_1)^2$ does not act as the identity on $V_x$ for any $n \ge 2$ and $x \in F^\times$.
- **Lean witness and repaired presentation**:
  - `Papers.arxiv_2401_08215.AffineAnGroup` (`Papers/arxiv_2401_08215/ConcreteModels.lean`) defines $W(\widetilde{A}_n)$ for $n \ge 2$ using the standard cycle Coxeter relations $s_i^2 = 1$ (`Papers.arxiv_2401_08215.affineAnGen_sq`), $(s_i s_{i+1})^3 = 1$ (`Papers.arxiv_2401_08215.affineAnGen_adj_cube`), and $(s_i s_j)^2 = 1$ for non-adjacent $i \ne j$ (`Papers.arxiv_2401_08215.affineAnGen_nonadj_sq`), on which every representation $V_x$ (`Papers.arxiv_2401_08215.affineAnRep`) and the simple quotient $V_1 / U$ (`Papers.arxiv_2401_08215.affineAnQuotRep`) descend cleanly.
  - `Papers.arxiv_2401_08215.affineAnRep_adj_sq_apply_zero`, `Papers.arxiv_2401_08215.affineAnRep_adj_sq_ne_one`, and `Papers.arxiv_2401_08215.affineAnGen_adj_sq_ne_one` verify on the genuine representation $V_x$ over any field $F$ (in particular $F = \mathbb{Q}$, characteristic $0$) and any $n \ge 2$, $x \in F^\times$ that $(s_0 s_1)^2(\alpha_0) = -\alpha_0 - \alpha_1$ and $(s_0 s_1)^2 \ne 1$, while `Papers.arxiv_2401_08215.affineAnRep_adj_cube_eq_one` confirms $(s_0 s_1)^3 = 1$.

## Source & Attribution

- **Title**: On exterior powers of reflection representations, II
- **Author**: Hongsheng Hu (School of Mathematics, Hunan University)
- **Source**: [https://arxiv.org/abs/2401.08215](https://arxiv.org/abs/2401.08215) (`arXiv:2401.08215v2`, revision dated January 28, 2025; published in *Canadian Journal of Mathematics*, 2025, DOI: [https://doi.org/10.4153/s0008414x25000215](https://doi.org/10.4153/s0008414x25000215))
- **Copyright**: Copyright © 2025 Hongsheng Hu, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the `CC BY 4.0` license, the licensed work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_08215.lean` and `Papers/arxiv_2401_08215/*.lean`, together with `README.md`, are an AI-generated formalization adapted from the source preprint `arXiv:2401.08215`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies an endorsement by the original author or licensor.

## Scope

Every definition, lemma, proposition, theorem, corollary, remark, and concrete example in the compiled LaTeX source (`ext-powers-II.tex`) is formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero custom or external axioms.

In particular:
- **Semisimplicity in characteristic zero** (Lemma 3.5) is proved from first principles via Chevalley's theorem on tensor and exterior powers of finite-dimensional semisimple group representations (`PaperLib/RepresentationTheory/Tensor/Semisimple.lean`).
- **Endomorphism scalarity and isomorphism rigidity** (Section 4 scalarity of exterior-power endomorphisms, Section 5 reconstruction, and Theorem 1.3) are established over arbitrary fields without requiring characteristic zero; characteristic zero enters only where semisimplicity of exterior powers is invoked (Lemma 3.5, Theorem 1.2, Corollary 1.5, and the Section 1.2 exterior-power family).
- **Statement notes**: see `## Formalization Notes` for a note on the printed exponent in the inline presentation of the affine Weyl group of type $\widetilde{A}_n$ in Section 1.2 (line 176).

## Mathematical Overview

Let $W$ be a group generated by a finite subset $S = \{s_1, \dots, s_k\}$. A finite-dimensional representation $(V, \rho)$ of $W$ over a field $F$ is a *reflection representation* of $(W, S)$ (`Papers.arxiv_2401_08215.IsReflectionRep`) if each generator $\rho(s_i)$ is a *generalized reflection* (`Papers.arxiv_2401_08215.IsGeneralizedReflection`), meaning $\rho(s_i)$ is diagonalizable on $V$ and $\mathrm{rank}(\rho(s_i) - \mathrm{id}_V) = 1$. Unlike classical Euclidean reflection groups studied by Steinberg, no $W$-invariant bilinear form is assumed.

1. **Irreducibility and pairwise non-isomorphism within a single representation (Theorem 1.2, `Papers.arxiv_2401_08215.mainTheorem1`)**:
   For any finite-dimensional irreducible reflection representation $(V, \rho)$ of $(W, S)$ over a field $F$ of characteristic $0$ (with $S$ nonempty and generating $W$), all exterior powers $\bigwedge^d V$ ($0 \le d \le \dim V$) are irreducible $W$-modules and pairwise non-isomorphic. Removing the symmetry assumption of Hu's earlier paper (`arXiv:2309.07720`), the proof extracts a subset $I \subseteq S$ of reflection vectors forming a basis of $V$ whose induced *associated digraph* $G_I$ (`Papers.arxiv_2401_08215.assocDigraph`) is weakly connected, shows that any $W$-endomorphism of $\bigwedge^d V$ acts by move-invariant scalars on pure exterior products of basis reflection vectors, and combines one-dimensionality of $\mathrm{End}_W(\bigwedge^d V)$ with characteristic-zero semisimplicity.
2. **Rigidity across distinct reflection representations (Theorem 1.3, `Papers.arxiv_2401_08215.mainTheorem2`)**:
   If $(V_1, \rho_1)$ and $(V_2, \rho_2)$ are finite-dimensional irreducible reflection representations of $(W, S)$ (over any field $F$) satisfying $\bigwedge^{d_1} V_1 \simeq \bigwedge^{d_2} V_2$ for integers $1 \le d_\iota \le \dim V_\iota - 1$ ($\iota = 1, 2$), then $d_1 = d_2$, $\dim V_1 = \dim V_2$, and $V_1 \simeq V_2$ as $W$-modules. For $d \ge 2$, the proof matches binomial eigenspace dimensions and reflection eigenvalues (`Papers.arxiv_2401_08215.prop_num`), transfers linear independence and reflection-vector bases between $V_1$ and $V_2$ (`Papers.arxiv_2401_08215.basis_iff_basis`, `Papers.arxiv_2401_08215.linearIndependent_iff_linearIndependent`), proves that the associated digraphs coincide (`Papers.arxiv_2401_08215.assocDigraph_eq`), constructs path-independent walk-product weights $z_i \in F^\times$ along undirected walks in $G_I$ (`Papers.arxiv_2401_08215.walkRatio_eq_div_isoRatioCoeff`, `Papers.arxiv_2401_08215.vertexRatio`), and verifies $W$-equivariance of $\alpha_i \mapsto z_i \beta_i$ (`Papers.arxiv_2401_08215.reconstructedEquiv`).
3. **Families of simple modules and Coxeter-group applications (Corollary 1.5 & Concrete Models)**:
   Combining Theorems 1.2 and 1.3 produces families of pairwise non-isomorphic simple $W$-modules (`Papers.arxiv_2401_08215.corollary1_5`, `Papers.arxiv_2401_08215.exteriorPower_family_isIrreducible_and_equiv_iff`). Applied to the one-parameter generalized geometric representations $V_x$ (irreducible for $x \in F^\times \setminus \{1\}$, reducible at $x = 1$ via `Papers.arxiv_2401_08215.not_isIrreducible_affineAnRep_one`) and the $n$-dimensional simple quotient $V_1 / U$ of the affine Weyl group of type $\widetilde{A}_n$ ($n \ge 2$), this yields the pairwise non-isomorphic irreducible exterior-power family of Section 1.2 (`Papers.arxiv_2401_08215.affineAnExtRep_isIrreducible_and_pairwise_noniso`), which is explicitly uncountable over $\mathbb{C}$ (`Papers.arxiv_2401_08215.affineAnExtRep_uncountable_simple_complex`). Sharpness of $1 \le d_\iota \le \dim V_\iota - 1$ and the general order-$2$ reflection determinant $\det(\rho(s)) = -1$ (Remark 1.4, `Papers.arxiv_2401_08215.IsReflectionRep.det_eq_neg_one_of_sq`), as well as failure of strong connectivity for two-vertex subdigraphs (Remark 4.4), are verified on $S_3$ and the directed $3$-cycle representation.

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2401_08215.lean` | Public re-export of all paper modules and top-level source correspondence |
| Section 2 | `Papers/arxiv_2401_08215/Preliminaries.lean` | Generalized reflections, reflection representations, digraphs, subset moves, associated digraphs, and binomial uniqueness lemmas |
| Section 3 (3.1–3.4) & Remark 1.4 | `Papers/arxiv_2401_08215/ExteriorPowers.lean` | Top exterior power determinant action, order-$2$ reflection determinant ($\det = -1$), reflection eigenspace decompositions and intersections on $\bigwedge^d V$, span-inclusion lemma, and degree uniqueness |
| Section 3 (3.5) & Section 4 | `Papers/arxiv_2401_08215/MainTheorem1.lean` | Characteristic-zero exterior-power semisimplicity, weakly connected reflection bases, move invariance of endomorphism eigenvalues, and Theorem 1.2 (`mainTheorem1`) |
| Section 5 (5.1–5.3) | `Papers/arxiv_2401_08215/DigraphCoincidence.lean` | Numerical/eigenvalue matching (`prop_num`), linear-independence and basis transfer, ratio identities, and coincidence of associated digraphs (`assocDigraph_eq`) |
| Section 5 (5.4) | `Papers/arxiv_2401_08215/WalkWeights.lean` | Edge ratios $z_{ij}$, undirected walk products, walk-independence (`vertexRatio`), and reconstructed linear equivalence $V_1 \simeq_F V_2$ |
| Section 5 (5.5) & Section 1.1 | `Papers/arxiv_2401_08215/MainTheorem2.lean` | Generator equivariance on and off $I$, Theorem 1.3 (`mainTheorem2`), Corollary 1.5 (`corollary1_5`), and the Section 1.2 $\widetilde{A}_n$ exterior-power family (including uncountability over $\mathbb{C}$) |
| Sections 1.1, 1.2 & 4 (Remarks) | `Papers/arxiv_2401_08215/ConcreteModels.lean` | Remark 1.4 ($S_3$ standard vs. sign representations), Section 1.2 ($\widetilde{A}_n$ representations $V_x$, reducibility of $V_1$, and $V_1/U$), and Remark 4.4 (directed $3$-cycle associated digraph) |
| General prerequisite | `PaperLib/RepresentationTheory/Tensor/Semisimple.lean` | Base-change descent/ascent and Chevalley's theorem for semisimplicity of tensor and exterior powers in characteristic zero |
