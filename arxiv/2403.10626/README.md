# Congruence Invariants of Matrix Mutation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Congruence invariants of matrix mutation* by Ahmet I. Seven and İbrahim Ünal (`arXiv:2403.10626v2`).

## Formalization Notes

- **Title**: *Congruence invariants of matrix mutation*
- **Authors**: Ahmet I. Seven and İbrahim Ünal
- **Copyright**: Copyright © 2024 Ahmet I. Seven and İbrahim Ünal (retained under CC BY 4.0)
- **Source**: `arXiv:2403.10626v2`, https://arxiv.org/abs/2403.10626; DOI: https://doi.org/10.1016/j.jpaa.2025.107920; *Journal of Pure and Applied Algebra* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties under Section 5 of CC BY 4.0)
- **Modifications / Adaptation Notice**: Companion formalization notes for the AI-generated Lean 4 formalization adapted from `arXiv:2403.10626v2`; no endorsement by or affiliation with the original authors is implied.

## Source & Attribution

- **Title**: *Congruence invariants of matrix mutation*
- **Authors**: Ahmet I. Seven and İbrahim Ünal (Middle East Technical University, Department of Mathematics, Ankara, Turkey)
- **Copyright**: Copyright © 2024 Ahmet I. Seven and İbrahim Ünal (retained under the source license below)
- **Source**: `arXiv:2403.10626v2` (dated October 18, 2024), https://arxiv.org/abs/2403.10626; published in *Journal of Pure and Applied Algebra* (2025), DOI: https://doi.org/10.1016/j.jpaa.2025.107920
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2403_10626.lean` and `Papers/arxiv_2403_10626/*.lean`) and companion documentation (`Papers/arxiv_2403_10626/README.md`) constitute an AI-generated formalization adapted from the source preprint `arXiv:2403.10626v2`, translating and mechanically verifying its mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples in Lean 4. No endorsement of this adaptation by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, theorem, proposition, lemma, corollary, remark, and worked matrix example in `arXiv:2403.10626v2` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero conditional hypotheses.

The paper classifies symmetric $n \times n$ integer matrices $A$ with even diagonal entries up to unimodular congruence modulo $4$ ($P^{\mathsf{T}} A P \equiv A' \pmod{4}$ with $\det(P) = \pm 1$), and applies this classification to symmetric quasi-Cartan companions of skew-symmetric integer matrices under Fomin–Zelevinsky matrix mutation:

1. **Modulo-$4$ block-diagonal normal forms (Theorem 1.1, Lemmas 2.1–2.2)**: Every even-diagonal symmetric integer matrix $A$ is unimodularly congruent modulo $4$ to a block-diagonal sum `mod4NormalForm r s t p m` of $r$ blocks $\begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$, $s$ blocks $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, $t$ blocks $\begin{bmatrix} 0 & 2 \\ 2 & 0 \end{bmatrix}$, $p$ blocks $[2]$, and $m$ blocks $[0]$.
2. **Associated $\mathbb{F}_2$-quadratic form and modulo-$2$ subspaces (Theorem 1.2, Lemmas 2.3–2.9)**: Using the associated $\mathbb{F}_2$-quadratic form $q_A(\overline{v}) = \frac{1}{2} v^{\mathsf{T}} A v \bmod 2$ and the filtration $\overline{V}_{000} \subseteq \overline{V}_{00} \subseteq \overline{V}_0 \subseteq \mathbb{F}_2^n$, unimodular congruence modulo $4$ is completely determined by $\dim_{\mathbb{F}_2}(\overline{V}_{000}) = m$ together with the $\mathbb{F}_2$-isometry class of $q_A$. Under the reduced parameter conditions (`IsReducedNormalFormParams`), the normal-form parameters $(r, s, t, p, m)$ are uniquely determined.
3. **Determinant congruences modulo $4$ (Corollary 1.3, Remark 1.4)**: Explicit characterizations of $\det(A) \equiv \pm 1, 2, 0 \pmod{4}$ via $\mathrm{rank}_{\mathbb{F}_2}(A)$, $\dim_{\mathbb{F}_2}(\overline{V}_0)$, $q_A(\overline{V}_0)$, and $\mathrm{Arf}(q_A)$, showing in particular that $\det(A) \bmod 4$ depends only on the $\mathbb{F}_2$-isometry class of $q_A$ and takes binary values within each parity of $n$.
4. **Mutation invariance and Casals' $\delta$-invariant (Proposition 1.5, Corollary 1.6, Theorem 1.7, Corollary 1.8, Sections 2.4–2.5)**: Skew-symmetric mutation preserves $\mathbb{Z}$-congruence and the $\mathbb{F}_2$-isometry class of the skew quadratic form $Q_B$. Consequently, any two symmetric quasi-Cartan companions $A, A'$ of mutation-equivalent skew-symmetric matrices $B, B'$ satisfy $\det(A) \equiv \det(A') \pmod{4}$, and $A, A'$ are congruent modulo $4$ if and only if $m = m'$. Specializing to Casals' canonical companion $\mathfrak{S}(B)$ yields the mutation invariance, binary range in $\mathbb{Z}/4\mathbb{Z}$, and exact separation criterion for Casals' $\delta$-invariant $\delta(B) = \det(\mathfrak{S}(B)) \bmod 4$, illustrated on the paper's $4 \times 4$ and $3 \times 3$ matrix examples.

Reusable linear-algebraic foundations for possibly degenerate alternating bilinear forms over arbitrary fields, finitely supported $\mathbb{F}_2$-quadratic Gauss sums, Dieudonné's symplectic-radical Arf formula, and Janssen's four-invariant classification of quadratic forms over $\mathbb{F}_2$ are formalized in `PaperLib.LinearAlgebra.BilinearForm.SymplecticRadicalBasis` and `PaperLib.LinearAlgebra.QuadraticForm.ArfClassification`. All paper-specific declarations live in the `Papers.arxiv_2403_10626` namespace.

## Module Mapping

| Source section / result (`arXiv:2403.10626v2`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1 (`sec:intro`), Equation (1.1) (`eq:normal`) | `Papers/arxiv_2403_10626/Basic.lean` | `IsEvenDiagSymm`, `IsUnimodular`, `IsCongruentInt`, `IsMod4Congruent`, `mod4NormalForm`, `IsNormalFormMod4`, `HasNormalFormMod4`, `det_mod4NormalForm` |
| Section 1, Equation (1.2) (`eq:V000`) | `Papers/arxiv_2403_10626/QuadraticForms.lean` | `intBilin`, `mod2Bilin`, `assocQuadForm`, `submoduleV0`, `submoduleV00`, `submoduleV000`, `subspaceV0Bar`, `subspaceV00Bar`, `subspaceV000Bar` |
| Section 1, Equation (1.3) (`eq:matrix-mutation`) | `Papers/arxiv_2403_10626/Defs.lean` | `IsQuasiCartan`, `isQuasiCartanCompanion_const_one_iff`, `IsMutationEquivalent`, `skewQuadForm`, `assocQuadForm_eq_skewQuadForm`, `casalsCompanion`, `casalsDelta` |
| Theorem 1.1 (`th:mod4`), Section 2.1, Lemmas 2.1–2.2 (`lem:mod4`, `lem:mod4-2`) | `Papers/arxiv_2403_10626/NormalForm.lean` | `exists_congr_mod4_weak_normalForm`, `exists_congr_mod4_evenOffDiag_zeroDiag`, `exists_hasNormalFormMod4`, `exists_unimodular_congr_mod4NormalForm` |
| Section 2.2, Lemmas 2.6–2.7 (`lem:q-congruence`, `lem:q-V0`) | `Papers/arxiv_2403_10626/NormalSubspaces.lean` | `equivalent_assocQuadForm_of_isCongruentInt`, `basisSubspaceV0BarOfCongr`, `basisSubspaceV000BarOfCongr`, `basisSubspaceV00BarOfPEqOneCongr`, `basisSubspaceV00BarOfPEqTwoCongr`, `assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff`, `assocQuadForm_image_subspaceV0Bar_eq_univ_iff` |
| Section 2.2, Lemmas 2.3–2.5, 2.7–2.9 (`lem:p`, `lem:r`, `lem:p-r`, `lem:mod4-unique`, `lem:normal-conj`) | `Papers/arxiv_2403_10626/ParamReductions.lean` | `hasNormalFormMod4_of_three_le_p`, `hasNormalFormMod4_of_two_le_r`, `hasNormalFormMod4_of_one_le_p`, `normalFormMod4_param_invariants`, `hasNormalFormMod4_param_invariants`, `isMod4Congruent_iff_of_hasNormalFormMod4` |
| Proposition 1.5 (`prop:skew-quad`), Corollary 1.6 (`cor:skew-quad`) | `Papers/arxiv_2403_10626/SkewMutation.lean` | `mutationCongrMatrix`, `IsMutationEquivalent.isCongruentInt`, `IsMutationEquivalent.equivalent_skewQuadForm`, `equivalent_assocQuadForm_of_isMutationEquivalent` |
| Theorem 1.2 (`th:mod4-unique`), Corollary 1.3 (`cor:det`), Remark 1.4 (`rem:det`), Theorem 1.7 (`th:mut`), Corollary 1.8 (`cor:delta`), Sections 2.4–2.5 (`sec:mut-proof`, `sec:delta-ex`) | `Papers/arxiv_2403_10626/MainResults.lean` | `isMod4Congruent_iff_of_isEvenDiagSymm`, `existsUnique_reduced_hasNormalFormMod4`, `det_mod4_eq_one_or_neg_one_iff_rank`, `det_mod4_eq_two_iff`, `det_mod4_eq_zero_iff`, `det_mod4_eq_of_equivalent_assocQuadForm`, `isMod4Congruent_companion_iff_param_m_eq`, `det_mod4_eq_of_isMutationEquivalent`, `IsMutationEquivalent.casalsDelta_eq`, `casalsDelta_ne_iff`, `not_isMod4Congruent_fourCycleCompanions`, `not_isMutationEquivalent_path3Skew_weightedPath3Skew` |
| Umbrella module | `Papers/arxiv_2403_10626.lean` | Publicly re-exports all eight modules above |
