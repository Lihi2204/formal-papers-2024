# A Result on the Chermak–Delgado Measure of a Finite Group (`arXiv:2408.16781`)

## Source & Attribution

- **Title**: *A result on the Chermak-Delgado measure of a finite group*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2024 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16781 (`arXiv:2408.16781`, dated August 15, 2024; `main.tex`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_16781.lean`, `Papers/arxiv_2408_16781/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a formalization in Lean 4 (using only standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of the definitions, introductory Chermak–Delgado properties, Theorem 1.1, abelian and non-abelian example families, and Corollary 1.2 from `arXiv:2408.16781` (`main.tex`).

In Corollary 1.2, the standard tacit nontriviality hypothesis $G \neq 1$ (`[Nontrivial G]`) is made explicit, since for the trivial group the sets of nontrivial cyclic and nontrivial abelian subgroups are both empty.

## Overview of Results

1. **Theorem 1.1**: Let $G$ be a finite group whose nontrivial cyclic subgroups $H \in C(G)^*$ all have the same Chermak–Delgado measure $m_G(H) = \lvert H \rvert \cdot \lvert C_G(H) \rvert$. Then $G$ is a TH-$p$-group for some prime $p$ with $\Omega_1(G) = Z(G)$. Moreover, if $\lvert G \rvert = p^n$, $\exp(G) = p^m$, and $\lvert Z(G) \rvert = p^k$, then $k \le n - 2m + 2$ (proved in $\mathbb{N}$ as $k + 2m \le n + 2$ and in $\mathbb{Z}$ as $(k : \mathbb{Z}) \le (n : \mathbb{Z}) - 2(m : \mathbb{Z}) + 2$).
2. **Abelian Case & Infinite Non-Abelian Families**: A finite abelian group satisfies the hypothesis of Theorem 1.1 if and only if it is an elementary abelian $p$-group for some prime $p$. Non-abelian infinite families satisfying the hypothesis include $Q_8 \times C_2^n$ for all $n \in \mathbb{N}$ (of order $2^{n+3}$ and constant cyclic measure $2^{n+4}$, specializing to $Q_8$ and $Q_8 \times C_2$) and $C_{p^2} \rtimes C_{p^2}$ for all primes $p$ (modeled by `SplitCyclicSq p`, of order $p^4$ and constant cyclic measure $p^5$, shown isomorphic to every non-abelian semidirect product $(\mathbb{Z}/p^2\mathbb{Z}) \rtimes_\varphi (\mathbb{Z}/p^2\mathbb{Z})$ and specializing to $C_4 \rtimes C_4$ and $C_9 \rtimes C_9$). Any non-abelian finite group with this property has order at least $8$, and at least $p^4 \ge 81$ when $p$ is odd.
3. **Corollary 1.2**: Let $G$ be a nontrivial finite group. If either
   - **(a)** $m_G(H_1) = m_G(H_2) = m^*(G)$ for all $H_1, H_2 \in C(G)^*$, or
   - **(b)** $m_G(H_1) = m_G(H_2)$ for all nontrivial abelian subgroups $H_1, H_2 \le G$,
   then either $G \simeq* C_p$ for some prime $p$ or $G \simeq* Q_8$ (with converse verifications for $C_p$ and $Q_8$).

## Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (definitions & introductory properties, lines 53–88) | [Defs.lean](Papers/arxiv_2408_16781/Defs.lean) | `Papers.arxiv_2408_16781.IsTHPGroup`, `Papers.arxiv_2408_16781.nontrivialCyclicSubgroups`, `Papers.arxiv_2408_16781.nontrivialAbelianSubgroups`, `Papers.arxiv_2408_16781.exists_chermakDelgadoMeasure_ne_of_nontrivial` (plus `PaperLib.GroupTheory.Finite.ChermakDelgado`) |
| Section 1 & 2 (Theorem 1.1, lines 73–75, 94–115) | [MainTheorem.lean](Papers/arxiv_2408_16781/MainTheorem.lean) | `Papers.arxiv_2408_16781.isPGroup_minFac_of_chermakDelgadoMeasure_const`, `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const`, `Papers.arxiv_2408_16781.center_exp_le_of_chermakDelgadoMeasure_const`, `Papers.arxiv_2408_16781.exists_isTHPGroup_and_exponents_le_of_chermakDelgadoMeasure_const`, `Papers.arxiv_2408_16781.isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const_thm` |
| Section 1 (abelian case & $Q_8 \times C_2^n$, line 77) | [Examples.lean](Papers/arxiv_2408_16781/Examples.lean) | `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_iff_exists_prime_isElementaryAbelianPGroup`, `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod`, `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two`, `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod_zmod_two` |
| Section 1 ($C_{p^2} \rtimes C_{p^2}$ & minimality bounds, line 77) | [SemidirectExamples.lean](Papers/arxiv_2408_16781/SemidirectExamples.lean) | `Papers.arxiv_2408_16781.SplitCyclicSq`, `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq`, `Papers.arxiv_2408_16781.nonempty_mulEquiv_splitCyclicSq_of_not_isMulCommutative`, `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_of_semidirect_zmod_sq`, `Papers.arxiv_2408_16781.eight_le_natCard_of_not_isMulCommutative_of_chermakDelgadoMeasure_const` |
| Section 1 & 2 (Corollary 1.2, lines 81–87, 117–122) | [Corollary.lean](Papers/arxiv_2408_16781/Corollary.lean) | `Papers.arxiv_2408_16781.existsUnique_subgroup_card_eq_prime_of_card_center_eq`, `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime`, `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_eq_max`, `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const_abelian`, `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const` |
| Paper umbrella | [arxiv-2408.16781.lean](Papers/arxiv_2408_16781/) | Re-exports `Defs`, `MainTheorem`, `Examples`, `SemidirectExamples`, and `Corollary` |
