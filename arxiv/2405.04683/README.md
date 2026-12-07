# Formalization of *Multicomplex Ideals, Modules and Hilbert Spaces* (`arXiv:2405.04683`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Derek Courchesne and Sébastien Tremblay
- **Title**: *Multicomplex Ideals, Modules and Hilbert Spaces*
- **Source**: `arXiv:2405.04683` (`main.tex`; published in *Advances in Applied Clifford Algebras*, Vol. 35, Art. 9, 2025)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`, zero custom axioms, and zero megatheorem dependencies.

## Formalization Notes

The notes below record statements that do not hold as stated found while formalizing Derek Courchesne and Sébastien Tremblay, *Multicomplex Ideals, Modules and Hilbert Spaces* (`arXiv:2405.04683`, `main.tex`). All counterexamples and amended theorems are formalized on genuine multicomplex modules and matrices satisfying every standing assumption of the paper in [`Errata.lean`](Papers/arxiv_2405_04683/Errata.lean).

### 1. Operator commutation with ket projectors (Section 4.3, lines 758–777)

- **Source location**: `main.tex`, Section 4.3 (`Linear operators`), Theorem and Proof at lines 758–777 (`arXiv:2405.04683`).
- **Note**: The compiled theorem states that a multicomplex linear operator $A : W \to W$ commutes with the ket projector $P_j : W \to V$ for $1 \le j \le 2^{n-1}$ if and only if $A W \subseteq V$. In the proof (line 764), the relation $0 = (P_j A - A P_j)\ket{\psi} = A_{\hat{j}}\ket{\psi}_{\hat{j}} - A\ket{\psi}_{\hat{j}}$ only evaluates $A$ on $\ket{\psi}_{\hat{j}} \in V$, not on arbitrary $\ket{\psi} \in W$. Whenever $n \ge 2$ (`Multicomplex ℝ (n + 2)`) and $W$ has rank $m \ge 1$, the identity operator $A = \mathrm{id}_W$ commutes with every $P_j$ while $\mathrm{id}_W(W) = W \not\subseteq V$; in fact, $\mathbb{M}_n$-linearity forces $A W \subseteq V \iff A = 0$ for $n \ge 2$.
- **Lean counterexample**:
  - `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le` (rank-1 bicomplex module `W = Multicomplex ℝ 2`, `A = LinearMap.id`, witnessing `canonIdem ℝ 1 0 ∉ complexSubspace w`).
  - `Papers.arxiv_2405_04683.erratum_commute_projKet_not_range_le_rank2` (rank-2 bicomplex module `W = Fin 2 → Multicomplex ℝ 2`, `A = LinearMap.id`).
- **Formalized statement**:
  - `Papers.arxiv_2405_04683.repaired_commute_projKet_iff_mapsTo_complexSubspace`: $A$ commutes with $P_j$ if and only if $A V \subseteq V$ (`∀ v ∈ complexSubspace w, A v ∈ complexSubspace w`), equivalently all $2^{n-1}$ projected operators $A_{\hat{k}}$ agree on $V$ (`Papers.arxiv_2405_04683.repaired_mapsTo_complexSubspace_iff_forall_projOpV_eq`).
  - `Papers.arxiv_2405_04683.repaired_range_le_complexSubspace_iff_eq_zero`: for $n \ge 2$ (`Multicomplex ℝ (n + 2)`), $A W \subseteq V$ holds if and only if $A = 0$.

### 2. Determinant vanishing index range (Section 4.2, line 723)

- **Source location**: `main.tex`, Section 4.2 (`Multicomplex matrices and determinants`), line 723 (`arXiv:2405.04683`).
- **Note**: Following the determinant splitting theorem ($\det A = \sum_{k=1}^{2^{n-1}} \varepsilon_k \det A_{\hat{k}}$), line 723 asserts that $\det A = 0$ if and only if $\det A_{\hat{l}} = 0$ for $l = 1, \ldots, m$, using the matrix dimension $m$ instead of the number of canonical idempotents $2^{n-1}$. Whenever $1 \le m < 2^{n-1}$, vanishing of the first $m$ projected determinants does not force $\det A = 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2405_04683.erratum_det_matrix_index_bound_one_by_one` on the $1 \times 1$ bicomplex matrix $A = (\varepsilon_2)$ (`n = 2`, `m = 1`), where $(A_{\hat{1}}) = (0)$ has $\det A_{\hat{1}} = 0$ while $\det A = \varepsilon_2 \neq 0$.
- **Formalized statement**:
  - `Papers.arxiv_2405_04683.repaired_det_matrix_eq_zero_iff`: for any $m \times m$ matrix $A$ over $\mathbb{M}_{n+1}$ (`Multicomplex ℝ (n + 1)`), $\det A = 0$ if and only if $\det A_{\hat{l}} = 0$ for all $l \in \{1, \ldots, 2^n\}$ (`Fin (2 ^ n)`).

## Source & Attribution

- **Title**: *Multicomplex Ideals, Modules and Hilbert Spaces*
- **Author(s)**: Derek Courchesne, Sébastien Tremblay
- **Copyright**: Copyright © 2024 Derek Courchesne, Sébastien Tremblay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04683v4 (`arXiv:2405.04683v4`); DOI: https://doi.org/10.1007/s00006-025-01373-y; Advances in Applied Clifford Algebras, Volume 35, Article 9 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

This formalization covers all definitions, lemmas, propositions, corollaries, and theorems in Sections 2–5 of `main.tex` (lines 71–972):

1. **Index shift (`n + 1`)**: In the paper, $\mathbb{M}_n$ denotes the $n$-th complexification of $\mathbb{R}$ with $2^{n-1}$ canonical idempotents for $n \ge 2$ (and $\mathbb{M}_1 \simeq \mathbb{C}$). In Lean, `Multicomplex ℝ n` matches $\mathbb{M}_n$ directly (`n = 0` is $\mathbb{R}$, `n = 1` is $\mathbb{C}$, `n = 2` is bicomplex, `n = 3` is tricomplex), and the canonical idempotent decomposition operates uniformly on `Multicomplex ℝ (n + 1)` for all $n \in \mathbb{N}$ with $2^n$ canonical idempotents indexed by `Fin (2 ^ n)`. Statements formulated for $n \ge 2$ in the paper hold uniformly for $n + 1 \ge 1$ (and standard idempotent splitting applies at $n + 2 \ge 2$).
2. **Verified source discrepancies**: Two compiled-source discrepancies in Section 4 (the operator commutation characterization at lines 758–777 and the determinant index bound at line 723) are shown not to hold as stated via counterexample on genuine multicomplex spaces and replaced by sharp amended theorems; see `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2405_04683/Errata.lean).
3. **Routine formalization conventions**: In Section 3.3 (line 549), the empty index subset $J = \emptyset$ corresponds to the zero ideal $\{0\}$ while nonempty $J$ corresponds to nontrivial ideals (`I ≠ ⊥`). In Section 4.1 (line 684), basis-change coefficients in the proof of projection-vanishing invariance are stated directly via canonical projections.

## Module Structure

| Paper Section | Content | Lean Module(s) |
|:--- |:--- |:--- |
| **§2** (lines 71–345) | Recursive multicomplex algebra $\mathbb{M}_n$, principal units, conjugation group $(\ddagger, \circ)$, standard & canonical idempotents, projections $P_j$, zero divisors, multiperplex subalgebra $\mathbb{D}_n$, product order, multiperplex norm | `PaperLib.Algebra.Multicomplex` ([`Defs`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Multicomplex/Defs.lean), [`Conjugation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Multicomplex/Conjugation.lean), [`Idempotent`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Multicomplex/Idempotent.lean), [`Perplex`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Multicomplex/Perplex.lean)), [`Preliminaries.lean`](Papers/arxiv_2405_04683/Preliminaries.lean) |
| **§3** (lines 346–554) | Multiperplex ideals ($\mathbb{R}\varepsilon_j$, $\bigoplus_{j\in J}\mathbb{R}\varepsilon_j$, $H_j$), ideal complexification & realization order isomorphism, multicomplex ideals, quotient isomorphism $\mathbb{M}_n / I_J \simeq I_{J^\complement}$ | [`Ideals.lean`](Papers/arxiv_2405_04683/Ideals.lean), [`PaperLib.Topology.ContinuousMap.Ideals.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/ContinuousMap/Ideals/Basic.lean) |
| **§4** (lines 555–819) | Free finite-rank $\mathbb{M}_n$-modules, basis rank invariance, complex subspace $V$, ket projectors $P_j$, null cone, $W = \bigoplus_k \varepsilon_k V$, matrices & determinants, linear operators, repaired commutation theorem | [`Modules.lean`](Papers/arxiv_2405_04683/Modules.lean) |
| **§5** (lines 820–972) | Multicomplex scalar product, fiber Hilbert spaces, induced $\mathbb{C}$-Hilbert space equivalence, Riesz representation, normalization, adjoint, outer products, self-adjoint spectral decomposition | [`Hilbert.lean`](Papers/arxiv_2405_04683/Hilbert.lean) |
| **§4.2–§4.3 formalization notes** | Compiling disproofs and sharp amended statements for lines 723 and 758–777 | [`Errata.lean`](Papers/arxiv_2405_04683/Errata.lean), `## Formalization Notes` |
| **Umbrella** | Re-exports all paper modules | [`Papers/arxiv-2405.04683.lean`](Papers/arxiv_2405_04683/) |

## Highlighted Results & Concrete Witnesses

- **Classification of multiperplex and multicomplex ideals (`Ideals.lean`)**: `Papers.arxiv_2405_04683.exists_finset_perplexIdeal_eq`, `Papers.arxiv_2405_04683.isAtom_perplexIdeal_iff`, `Papers.arxiv_2405_04683.isMaximal_perplexIdeal_iff`, `Papers.arxiv_2405_04683.idealOrderIso`, `Papers.arxiv_2405_04683.exists_finset_mplexIdeal_eq`, `Papers.arxiv_2405_04683.quotientMplexSumIdealEquiv`, `Papers.arxiv_2405_04683.quotientMplexSumIdealPiEquiv`.
- **Free $\mathbb{M}_n$-module decomposition & matrices (`Modules.lean`)**: `Papers.arxiv_2405_04683.not_inNullCone_of_mem_basis`, `Papers.arxiv_2405_04683.directSum_idemComplexSubspace`, `Papers.arxiv_2405_04683.finrank_complex_module`, `Papers.arxiv_2405_04683.projKetBasis`, `Papers.arxiv_2405_04683.det_matrix_eq_sum_canonIdem`, `Papers.arxiv_2405_04683.isUnit_matrix_iff_not_isSingularMatrix`, `Papers.arxiv_2405_04683.matrix_inv_eq_sum_canonIdem`, `Papers.arxiv_2405_04683.commute_projKet_iff_mapsTo_complexSubspace`, `Papers.arxiv_2405_04683.projOpVAlgEquiv`.
- **Multicomplex Hilbert spaces & spectral theorem (`Hilbert.lean`)**: `Papers.arxiv_2405_04683.mplexInner_eq_sum_projInner`, `Papers.arxiv_2405_04683.ComplexHilbertOfMplex`, `Papers.arxiv_2405_04683.isMplexInnerProductSpace_inducedMplexInner`, `Papers.arxiv_2405_04683.mplex_riesz_representation`, `Papers.arxiv_2405_04683.exists_normalized_of_not_inNullCone`, `Papers.arxiv_2405_04683.mplexAdjoint`, `Papers.arxiv_2405_04683.sum_outerProd_eq_id`, `Papers.arxiv_2405_04683.eigenvalue_mem_multiperplex_of_isMplexSelfAdjoint`, `Papers.arxiv_2405_04683.mplexInner_eq_zero_of_isMplexSelfAdjoint_eigenpair`, `Papers.arxiv_2405_04683.spectral_decomposition`.
- **Non-degenerate intended-domain witnesses**: `Papers.arxiv_2405_04683.bicomplex_ideals_witness`, `Papers.arxiv_2405_04683.bicomplex_module_witness`, and `Papers.arxiv_2405_04683.bicomplex_hilbert_witness` verify joint satisfiability of all hypotheses and main theorems on bicomplex algebras and rank-2 modules (`Fin 2 → Multicomplex ℝ 2`) equipped with non-diagonal matrices and operators.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2405_04683'
lake exe module-system PaperLib Papers
```
