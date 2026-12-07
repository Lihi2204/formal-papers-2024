# How to Get the Random Graph with Non-Uniform Probabilities? (`arXiv:2405.16142`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all definitions, lemmas, introduction observations, main
characterization theorem, and $t$-uniform hypergraph generalization from Leonardo N. Coregliano,
Jarosław Swaczyna, and Agnieszka Widz, *"How to Get the Random Graph with Non-Uniform
Probabilities?"*, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: How to Get the Random Graph with Non-Uniform Probabilities?
- **Authors**: Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz
- **Copyright**: Copyright © 2025 Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz
  (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2405.16142v1` (submitted 2024-05-25, <https://arxiv.org/abs/2405.16142>);
  published in *The Electronic Journal of Combinatorics* (2025), DOI:
  <https://doi.org/10.37236/12960>; staged LaTeX source in `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_16142.lean`
  and `Papers/arxiv_2405_16142/*.lean`) and its accompanying documentation (`README.md`) are an
  AI-generated formalization adapted from the source article, translating and formalizing the
  mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Summary

Given a sequence $(p_n)_{n \in \mathbb{N}}$ in $[0, 1]$ and a countably infinite vertex set $V$,
assign each unordered pair $\{v, w\} \in [V]^2$ probability $p_{f(\{v, w\})}$ along a bijection
$f : [V]^2 \to \mathbb{N}$ independently across pairs (`ProbabilityTheory.bernoulliProductMeasure`
on `{e : Finset V // e.card = 2} → Bool`). The formalization establishes the full characterization
and $0$/$1$-law dichotomy:

1. There exists a bijection $f : [V]^2 \to \mathbb{N}$ generating the Rado graph (`TauCeti.radoGraph`)
   almost surely (`measure = 1`);
2. There exists a bijection $f : [V]^2 \to \mathbb{N}$ generating the Rado graph with positive
   probability (`0 < measure`);
3. For every $k \in \mathbb{N}$, both series $\sum_{n=0}^\infty p_n^k$ and
   $\sum_{n=0}^\infty (1 - p_n)^k$ diverge;

together with the analogous theorem for the Random $t$-Uniform Hypergraph ($t \ge 2$) via
property $(\star_t)$ and an explicit back-and-forth uniqueness proof.

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1 (Property $(\star)$ and consequences) | `HypergraphRado.lean` | `SimpleGraph.hasExtensionProperty_iff_forall_disjoint`, `HasExtensionProperty.infinite_setOf_wellConnected`, `infinite_vertices`, `infinite_edgeSet`, `infinite_nonEdgeSet`, `hasExtensionProperty_iff_card_eq` |
| Section 1 (Question 1.2 model & Borel–Cantelli) | `RandomModel.lean` | `ProbabilityTheory.bernoulliProductMeasure`, `edgePatternEvent`, `bernoulliProductMeasure_infinite_edgePatternEvent_eq_one`, `ae_finite_edgePatternEvent`, `randomSimpleGraph`, `randomUniformHypergraph` |
| Section 1 (uniform `[ε, 1 - ε]`, summable `p`, permutation non-invariance) | `MainTheorem.lean` | `bernoulliProductMeasure_radoGraph_eq_one_of_mem_Icc`, `bernoulliProductMeasure_radoGraph_eq_one_const`, `bernoulliProductMeasure_radoGraph_eq_zero_of_summable`, `exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge`, `exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_le` |
| Section 2 (Lemma 2.1, Lemma 2.2, Lemma 2.3) | `Preliminaries.lean` | `not_summable_prod_mul_add_of_antitone`, `exists_split_subseq_not_summable_pow`, `RadoIndexSet`, `radoTerm`, `exists_inj_radoIndexSet_not_summable` |
| Section 3 (Theorem 3.1, Question 1.2, `0`/`1`-law) | `MainTheorem.lean` | `tfae_radoGraph_bernoulliProductMeasure`, `exists_bernoulliProductMeasure_radoGraph_eq_one_iff`, `exists_bernoulliProductMeasure_radoGraph_pos_iff`, `bernoulliProductMeasure_radoGraph_dichotomy`, `*_of_countable` |
| Section 3 (`p_n = 1 / log (n + 3)` witness) | `Preliminaries.lean`, `MainTheorem.lean` | `invLogShiftSeq`, `not_summable_invLogShiftSeq_pow`, `not_summable_one_sub_invLogShiftSeq_pow`, `exists_equiv_radoGraph_prob_one_and_prob_zero_invLogShiftSeq` |
| Section 3 (Property $(\star_t)$, Random $t$-Hypergraph) | `HypergraphRado.lean` | `Hypergraph.HasUniformExtensionProperty`, `Hypergraph.radoHypergraph`, `hasUniformExtensionProperty_radoHypergraph`, `nonempty_iso_of_hasUniformExtensionProperty`, `nonempty_iso_radoHypergraph_iff` |
| Section 3 (Theorem 3.2, `p = 1/2`, `t = 3` witnesses) | `HypergraphTheorem.lean` | `bernoulliProductMeasure_radoHypergraph_half_eq_one`, `tfae_radoHypergraph_bernoulliProductMeasure`, `bernoulliProductMeasure_radoHypergraph_dichotomy`, `exists_equiv_radoHypergraph_three_invLogShiftSeq`, `bernoulliProductMeasure_radoHypergraph_three_half_pow_eq_zero` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2405_16142`
- See `## Formalization Notes` below.

## Formalization Notes

None.
