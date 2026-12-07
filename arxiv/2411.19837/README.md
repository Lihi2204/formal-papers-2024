# The Connectivity of the Normalising and Permuting Graph of a Finite Soluble Group

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (none found).

## Source & Attribution

- **Title**: *The connectivity of the normalising and permuting graph of a finite soluble group*
- **Author(s)**: Eoghan Farrell, Chris Parker
- **Copyright**: Copyright © 2024 Eoghan Farrell, Chris Parker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19837 (`arXiv:2411.19837v2`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Eoghan Farrell and Chris Parker, *"The connectivity of the normalising and permuting graph of a finite soluble group"* (`arXiv:2411.19837`, submitted 2024-11-29; compiled source `Normalising_and_Permuting_Graphs.tex`), entirely inside `namespace Papers.arxiv_2411_19837` and completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external axioms, and no megatheorems.

Every compiled definition, preliminary lemma, Frobenius connectivity theorem, minimal-normal-subgroup distance bound, diameter bound, and sharpness construction in the paper is formalized and proved in Lean 4 under standard Lean axioms, including:

- Complete Lean 4 proofs of the external group-theoretic results cited in Sections 1–3 (Itô's theorem on permutable abelian subgroups, Burnside's classification of $p$-groups without non-cyclic abelian subgroups, the coprime non-cyclic abelian centralizer-sum lemma, Aschbacher's fixed-point lemma Theorem 36.2, Aschbacher (24.9) for cyclic $r$-groups, Thompson's fixed-point-free nilpotency lemma for finite soluble groups, and the classical properties of Frobenius groups).
- A pure algebraic Lean 4 proof (replacing the paper's Section 6 Magma check) that the finite soluble group $G = \mathbb{F}_5^6 \rtimes H$ of order $5^6 \cdot 3^2 \cdot 2^2$ is not a Frobenius group and satisfies $\mathrm{edist}_{\Psi(G)}(x, x^w) \ge 6$ and $\mathrm{edist}_{\Gamma(G)}(x, x^w) \ge 6$, attaining $\mathrm{diam}(\Gamma(G)) = \mathrm{diam}(\Psi(G)) = 6$.
- Both `SimpleGraph.Preconnected` (valid for all finite soluble groups $G$, including the trivial group whose vertex set $G^{\#}$ is empty) and `SimpleGraph.Connected` (requiring `[Nontrivial G]`, matching Mathlib's `Nonempty` vertex-set convention) versions of the main theorems.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2411_19837.lean`](Papers/arxiv_2411_19837/) | Top-level umbrella exporting all 11 modules of `Papers.arxiv_2411_19837`. |
| [`Graphs.lean`](Papers/arxiv_2411_19837/Graphs.lean) | Section 1: graphs $\mathrm{K}(G) \le \Gamma(G) \le \Psi(G) \le \Sigma(G)$ and $\Gamma(G) \le \mathcal{E}(G)$ on `NonTrivialElem G`, Itô's theorem (`ito_isSolvable_of_arePermutable`), conjugation isomorphisms (`normalisingGraphConjIso`, `permutingGraphConjIso`), diameter-$\le 2$ criteria, and subset distance `setEdist`/`setDist`. |
| [`AschbacherAbelian.lean`](Papers/arxiv_2411_19837/AschbacherAbelian.lean) | Abelian $Q$ case of Aschbacher's fixed-point lemma (`aschbacher_exists_nonzero_fixed_of_abelian`), Fermat prime arithmetic, weight-space decomposition over $\overline{\mathrm{GF}(p)}$, and monomial-basis centralizer dimension bounds. |
| [`Aschbacher.lean`](Papers/arxiv_2411_19837/Aschbacher.lean) | Section 2, Lemma `\label{Aschbacher}`: full proof of Aschbacher's fixed-point lemma (`aschbacher_exists_nonzero_fixed`) via extraspecial-type reduction and symplectic commutator form, plus subgroup-action bridge `aschbacher_subgroup_exists_centralizer_ne_bot`. |
| [`Thompson.lean`](Papers/arxiv_2411_19837/Thompson.lean) | Section 2, Lemma `\label{Thompson}`: Thompson's nilpotency lemma (`isNilpotent_of_fixedPointFree_prime_order`, `isNilpotent_subgroup_of_fixedPointFree_conj`) and coprime centralizer lifting (`fixedPointFree_conj_lifts_centralizer`). |
| [`Preliminaries.lean`](Papers/arxiv_2411_19837/Preliminaries.lean) | Section 2: Burnside's $p$-group classification (`isCyclic_or_quaternion_of_no_noncyclic_abelian`, Lemma `\label{no non cyclic subgroup in P group}`), coprime non-cyclic abelian action (`iSup_fixedPoints_eq_top_of_not_isCyclic_abelian`, `exists_mem_centralizer_ne_one_of_not_isCyclic_abelian`, Lemma `\label{cyclic subgroups}`), Aschbacher (24.9) for cyclic $r$-groups (`eq_one_of_fixes_ohm_one_of_isCyclic`), and prime-order vertex replacement. |
| [`Frobenius.lean`](Papers/arxiv_2411_19837/Frobenius.lean) | Section 3: Frobenius group properties (`frobenius_properties`, Lemma `\label{Frobenius}`), normality of prime-order cyclic subgroups in odd-order soluble Frobenius complements (`normal_zpowers_of_prime_order_of_odd_frobeniusComplement`, Lemma `\label{odd sol frobenius}`), connected components (`frobenius_connectedComponents_of_not_preconnected`, Lemma `\label{connected components}`), and connectivity/diameter-$\le 4$ characterization (`frobenius_not_preconnected_iff`, `frobenius_diam_le_four_of_preconnected`, Proposition `\label{disconnected}`). |
| [`MinimalNormalDistance.lean`](Papers/arxiv_2411_19837/MinimalNormalDistance.lean) | Section 4: Lemmas `\label{lem:odd order}`, and Theorem `\label{norm distance}` (`setEdist_minimalNormal_le_three_or_frobenius`). |
| [`SharpnessExample.lean`](Papers/arxiv_2411_19837/SharpnessExample.lean) | Section 6: explicit group `SharpnessGroup` $= \mathbb{F}_5^6 \rtimes H$ of order $5^6 \cdot 3^2 \cdot 2^2$, proof that it is non-Frobenius (`not_exists_isFrobeniusComplement_sharpnessGroup`), and algebraic proof of $\mathrm{edist}_{\Psi(G)}(x, x^w) \ge 6$ (`six_le_edist_permutingGraph_sharpnessGroup`, `six_le_edist_normalisingGraph_sharpnessGroup`). |
| [`DiameterClaims.lean`](Papers/arxiv_2411_19837/DiameterClaims.lean) | Section 5: subgroup and Hall $\pi'$-subgroup helpers together with Claims `\label{clm1}`–`\label{clm3.5}`, and `\label{clm7}` (`minimalNormal_obstruction_claims`, `not_isPGroup_of_mem_normalizer`, `center_le_centralizer_of_prime_order`). |
| [`DiameterBound.lean`](Papers/arxiv_2411_19837/DiameterBound.lean) | Section 5: Claims (4)–(7) and diameter bound $\mathrm{diam}(\Gamma(G)) \le 6$ for non-Frobenius finite soluble groups (`normalisingGraph_ediam_le_six_of_not_frobenius`, `normalisingGraph_preconnected_of_not_frobenius`, `normalisingGraph_diam_le_six_of_not_frobenius`, `normalisingGraph_connected_of_not_frobenius`). |
| [`MainTheorems.lean`](Papers/arxiv_2411_19837/MainTheorems.lean) | Section 1 & Section 6 synthesis: Theorem `\label{Diam 6}` (`normalisingGraph_not_preconnected_iff`, `normalisingGraph_connectedComponent_diam_le_two_of_not_preconnected`, `normalisingGraph_diam_le_six_of_preconnected`, `exists_finite_soluble_normalisingGraph_diam_eq_six`, `theorem_diam_six`, `theorem_diam_six_connected`) and Corollary `\label{cor:permuting graphs}` (`permutingGraph_preconnected_iff`, `permutingGraph_diam_le_six_of_preconnected`, `exists_finite_soluble_permutingGraph_diam_eq_six`, `corollary_permuting_graphs`, `corollary_permuting_graphs_connected`). |
