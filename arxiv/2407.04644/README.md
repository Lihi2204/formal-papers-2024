# Spectrality and Monoids (`arXiv:2407.04644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization covers Amartya Goswami, *Spectrality and monoids*, `arXiv:2407.04644v1` (published in *Palest. J. Math.*, 14(1), (2025), pp. 423–426). During formalization, one statement discrepancy arising from the nonempty-ideal convention in Section 2 was identified, verified via a concrete commutative-monoid counterexample, and resolved in full under both natural interpretations.

### 1. Nonempty Ideals, Arbitrary Intersections, and Sobriety of $\mathcal{I}^+_M$

#### Source Location

- `main.tex` (`arXiv:2407.04644v1`):
  - Section 2 (Preliminaries): defines an ideal of a commutative monoid $(M, \cdot, 1)$ to be a **nonempty** subset $I \subseteq M$ closed under multiplication by $M$, states that the intersection $\bigcap_{\lambda \in \Lambda} I_\lambda$ of any family of ideals is again an ideal, and concludes that the set $\mathcal{I}_M$ of ideals of $M$ is an algebraic complete lattice.
  - Section 3, Theorem 3.1 and its proof in Steps (1) and (3): concludes that for every commutative monoid $M$, the space $\mathcal{I}^+_M$ of proper ideals endowed with the coarse lower topology is a spectral space, invoking Priestley's theorem on $\mathcal{I}_M$ in Step (1) and deducing sobriety in Step (3) from the singleton-closure identity $\mathcal{C}_I = \mathcal{V}_I$.

#### Mathematical Explanation

In a commutative monoid $(M, \cdot, 1)$ without a zero (absorbing) element, a finite intersection of nonempty ideals is always nonempty (`SemigroupIdeal.nonempty_biInf_of_finite`), since $a \in I$ and $b \in J$ imply $a b \in I \cap J$. However, the intersection of an **infinite** family of nonempty ideals can be empty:

- Take the commutative monoid $M = \mathrm{Multiplicative}\,\mathbb{N}$ (isomorphic to $(\mathbb{N}, +, 0)$). The principal ideals $I_n = \{ \mathrm{ofAdd}(k) \mid k \ge n \}$ ($n \in \mathbb{N}$) are all nonempty, yet $\bigcap_{n \in \mathbb{N}} I_n = \emptyset$ (`SemigroupIdeal.multiplicativeNat_iInf_eq_bot`), so the poset $\mathcal{I}_M$ of strictly nonempty ideals has no least element (`SemigroupIdeal.multiplicativeNat_not_exists_least_nonempty`) and is not a complete lattice.
- Consequently, Priestley's theorem (`[P94, Theorem 4.2]`) does not apply to strictly nonempty ideals of $M = \mathrm{Multiplicative}\,\mathbb{N}$ in Step (1). Moreover, in Step (3), verifying $\mathcal{C}_I = \mathcal{V}_I$ for each $I \in \mathcal{I}^+_M$ shows that closures of singletons have the expected upper-cone form, but does not establish that every nonempty irreducible closed set $K \subseteq \mathcal{I}^+_M$ equals $\mathcal{V}_I$ for some $I \in \mathcal{I}^+_M$.
- Specifically, on $M = \mathrm{Multiplicative}\,\mathbb{N}$, the proper nonempty ideals are $\{I_n \mid n \ge 1\}$ ordered by $I_m \subseteq I_n \iff m \ge n$, and every subbasic closed set $\mathcal{V}_{I_k} = \{I_1, \dots, I_k\}$ ($k \ge 1$) is finite (while $\mathcal{V}_{I_0} = \emptyset$). Thus the entire space $\mathcal{I}^+_M$ is nonempty, closed, and irreducible (it is infinite, whereas all proper closed subsets are finite), yet no $I_k \in \mathcal{I}^+_M$ has closure equal to $\mathcal{I}^+_M$. Hence $\mathcal{I}^+_M$ is not quasi-sober and therefore not a spectral space, even though it is quasi-compact, $T_0$, and satisfies $\mathcal{C}_I = \mathcal{V}_I$ at every point.

(Note: many authors in multiplicative ideal theory tacitly assume that a monoid $M$ possesses an absorbing element $0 \in M$—as in the multiplicative monoid of a ring—or else include $\emptyset$ as the bottom ideal of $M$; under either convention, the discrepancy disappears.)

#### Counterexample in Lean

- `SemigroupIdeal.multiplicativeNat_iInf_eq_bot` and `SemigroupIdeal.multiplicativeNat_not_exists_least_nonempty` (`PaperLib/GroupTheory/Semigroup/IdealLattice.lean`): on the commutative monoid `Multiplicative ℕ`, the descending chain of nonempty principal ideals has empty intersection and `Multiplicative ℕ` admits no least nonempty ideal.
- `Papers.arxiv_2407_04644.NonemptyProperIdeal.isIrreducible_univ_multiplicativeNat`, `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_quasiSober_multiplicativeNat`, and `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_spectralSpace_multiplicativeNat` (`Papers/arxiv_2407_04644/Main.lean`): on `Multiplicative ℕ`, `NonemptyProperIdeal (Multiplicative ℕ)` (satisfying the hypotheses of Section 2) is nonempty and its underlying space is irreducible, yet it is neither quasi-sober nor spectral.

#### Amended Statements in Lean

Both natural repairs are formalized and proved in full:

1. **Admitting the empty ideal (`Papers.arxiv_2407_04644.ProperIdeal M`)**: When $\emptyset$ is included as the bottom element of $\mathcal{I}_M$ (`SemigroupIdeal M`), $\mathcal{I}_M$ is an algebraic complete lattice for every magma `M`, and `ProperIdeal M` endowed with the coarse lower topology is unconditionally a spectral space for every monoid `M` (`Papers.arxiv_2407_04644.ProperIdeal.instSpectralSpace` in `Papers/arxiv_2407_04644/Main.lean`, proved via Steps (1)–(4) and Lemma 3.2).
2. **Strictly nonempty proper ideals (`Papers.arxiv_2407_04644.NonemptyProperIdeal M`)**: For any monoid `M` possessing a least nonempty left ideal (the semigroup kernel), `NonemptyIdeal M` is an algebraic complete lattice and `NonemptyProperIdeal M` is a spectral space (`Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_of_exists_least_nonempty`), which applies automatically to every `MonoidWithZero M` (`Papers.arxiv_2407_04644.NonemptyProperIdeal.instSpectralSpaceOfMonoidWithZero`). For commutative monoids `M`, this condition is both necessary and sufficient (`Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_exists_least_nonempty` and `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_nonempty_sInf_forall`).

## Source & Attribution

- **Title**: *Spectrality and monoids*
- **Author**: Amartya Goswami
- **Copyright**: Copyright © 2024 Amartya Goswami (retained under the source paper license below)
- **Source**: https://arxiv.org/abs/2407.04644v1 (`arXiv:2407.04644v1`; published in *Palest. J. Math.*, 14(1), (2025), pp. 423–426)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2407_04644/` (together with `Papers/arxiv_2407_04644.lean` and `README.md`) constitute an AI-generated formalization adapted from the source e-print above, translating its definitions, lemmas, theorems, and proofs into Lean 4 and documenting statement refinements in `## Formalization Notes`. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

This directory formalizes Amartya Goswami, *Spectrality and monoids* (`arXiv:2407.04644v1`), in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no unproved hypotheses.

All mathematical content of the paper (Sections 2 and 3; Section 1 is a literature overview) is formalized:

1. **Ideal lattices and the coarse lower topology**:
   - The complete algebraic lattice `SemigroupIdeal M` of left semigroup ideals of a magma or monoid `M` (where `⊥` is the empty ideal), Priestley's theorem that every algebraic complete lattice equipped with its lower topology is a spectral space (`Topology.IsLower.spectralSpace` and `Topology.WithLower.spectralSpace` in `PaperLib.Topology.Order.LowerSpectral`), and the algebraic lattice and intersection-stability theory of semigroup ideals (`PaperLib.GroupTheory.Semigroup.IdealLattice`).
   - Both standard conventions for proper ideals of a monoid `M` equipped with the coarse lower topology generated by the closed subbasis $\mathcal{V}_J = \{I \mid J \subseteq I\}$:
     - `Papers.arxiv_2407_04644.ProperIdeal M` (proper left ideals allowing the empty ideal `⊥`), and
     - `Papers.arxiv_2407_04644.NonemptyProperIdeal M` (strictly nonempty proper left ideals $\mathcal{I}^+_M$, paired with strictly nonempty left ideals `Papers.arxiv_2407_04644.NonemptyIdeal M` representing $\mathcal{I}_M$ in Section 2).
2. **Open-subspace criterion (Lemma 3.2)**:
   - `Papers.arxiv_2407_04644.isSpectralSpace_of_isOpen_subtype`: every quasi-compact, sober, open subspace of a spectral space is a spectral space.
3. **Spectrality of proper ideals (Theorem 3.1) and exact characterization**:
   - **Admitting the empty ideal (`ProperIdeal M`)**: For every monoid `M` (not necessarily commutative), all four steps of Section 3 (Steps (1)–(4)) hold unconditionally, and `ProperIdeal M` endowed with the coarse lower topology is a spectral space (`Papers.arxiv_2407_04644.ProperIdeal.instSpectralSpace`).
   - **Strictly nonempty proper ideals (`NonemptyProperIdeal M`)**: Quasi-compactness (`instCompactSpace`), the singleton-closure identity $\mathcal{C}_I = \mathcal{V}_I$ (`closure_singleton_eq_closedSubbasisSet`), $T_0$ separation (`instT0Space`), and openness in `NonemptyIdeal M` (`isOpenEmbedding_toNonemptyIdeal`) hold unconditionally. However, as recorded in `## Formalization Notes`, when $M$ lacks a least nonempty ideal (such as $M = \mathrm{Multiplicative}\,\mathbb{N}$), arbitrary intersections of nonempty ideals can be empty and $\mathcal{I}^+_M$ fails sobriety (`not_quasiSober_multiplicativeNat`, `not_spectralSpace_multiplicativeNat`). We prove the sharp necessary-and-sufficient criterion for commutative monoids: `NonemptyProperIdeal M` is a spectral space if and only if `M` possesses a least nonempty ideal (`spectralSpace_iff_exists_least_nonempty`), which holds unconditionally for every monoid with zero (`instSpectralSpaceOfMonoidWithZero`).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) | — | Historical survey (no formalizable statements) |
| Section 2 (Preliminaries — monoid ideals, algebraic lattices, spectral spaces, coarse lower topology) | `PaperLib.GroupTheory.Semigroup.IdealLattice`, `PaperLib.Topology.Order.LowerSpectral`, `Papers.arxiv_2407_04644.Defs` | `SemigroupIdeal.instIsCompactlyGenerated`, `Topology.IsLower.spectralSpace`, `Papers.arxiv_2407_04644.ProperIdeal`, `Papers.arxiv_2407_04644.NonemptyIdeal`, `Papers.arxiv_2407_04644.NonemptyProperIdeal`, `ProperIdeal.coarseLowerTopology`, `NonemptyProperIdeal.coarseLowerTopology`, `NonemptyIdeal.completeLatticeOfLeast` |
| Section 3, Lemma 3.2 | `Papers.arxiv_2407_04644.Main` | `Papers.arxiv_2407_04644.isSpectralSpace_of_isOpen_subtype` |
| Section 3, Theorem 3.1 and Steps (1)–(4) | `Papers.arxiv_2407_04644.Main` | `Papers.arxiv_2407_04644.spectralSpace_withLower`, `ProperIdeal.instCompactSpace`, `ProperIdeal.closure_singleton_eq_closedSubbasisSet`, `ProperIdeal.instT0Space`, `ProperIdeal.instQuasiSober`, `ProperIdeal.isOpenEmbedding_toWithLower`, `ProperIdeal.instSpectralSpace`, `NonemptyProperIdeal.instCompactSpace`, `NonemptyProperIdeal.spectralSpace_of_exists_least_nonempty`, `NonemptyProperIdeal.instSpectralSpaceOfMonoidWithZero`, `NonemptyProperIdeal.spectralSpace_iff_exists_least_nonempty`, `NonemptyProperIdeal.not_spectralSpace_multiplicativeNat` |
