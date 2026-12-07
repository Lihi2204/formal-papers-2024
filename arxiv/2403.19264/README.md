# Distinguishing Polynomials of Graphs (`arXiv:2403.19264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Distinguishing Polynomials of Graphs* by Mohammad Hassan Shirdareh
Haghighi, Amir Mohammad Ghazanfari, and Seyed Ali Reza Talebpour Shirazi Fard (`arXiv:2403.19264`).

## Source & Attribution

- **Title**: *Distinguishing Polynomials of Graphs*
- **Author(s)**: Mohammad Hassan Shirdareh Haghighi, Amir Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard
- **Copyright**: Copyright © 2024 Mohammad Hassan Shirdareh Haghighi, Amir Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19264v1 (`arXiv:2403.19264v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, corollary, and example in
`main.tex` (`arXiv:2403.19264`) is formalized in
`namespace Papers.arxiv_2403_19264` on canonical `SimpleGraph`, `DihedralGroup`,
`descPochhammer`, and `SimpleGraph.IsDistinguishingColoring` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with three minor source typos in eq. (1.2),
Example 1.4(3), and Example 3.6 documented with counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2403.19264/Defs.lean` | Section 1: Def. 1.1, eqs. (1.1)–(1.2), Thm. 1.2, Def. 1.3 | `SupportsAut`, `coloringStabilizer`, `ColoringEquiv`, `distinguishingCount`, `nonEquivDistinguishingCount`, `nonEquivExactDistinguishingCount`, `nonEquivDistinguishingCount_eq_sum`, `erratum_eq_phi_phi_counterexample`, `distinguishingPoly`, `distinguishingPoly_eval_nat`, `distinguishingPoly_monic_and_natDegree`, `distinguishingPoly_compl`, `distinguishingPoly_eq_of_iso` |
| `Papers/arxiv-2403.19264/BasicExamples.lean` | Section 1: Ex. 1.4 (1–6), path $\Phi_k(P_n)$ remark | `distinguishingPoly_top`, `distinguishingPoly_eq_X_pow_iff`, `distinguishingPoly_starGraph`, `distinguishingPoly_starGraph_one`, `erratum_example_star_one_counterexample`, `erratum_example_star_expanded_counterexample`, `distinguishingPoly_twoK2`, `distinguishingPoly_cycleGraph_four`, `distinguishingPoly_sum_unit_of_no_isolated`, `distinguishingPoly_pathGraph`, `two_mul_nonEquivDistinguishingCount_pathGraph` |
| `Papers/arxiv-2403.19264/CycleAut.lean` | Section 2: $\mathrm{Aut}(C_n) \simeq D_{2n}$, Lemmas 2.1–2.4, eq. (2.1), Cor. 2.5 | `cycleGraphAutEquivDihedral`, `vertexReflection`, `edgeReflection`, `dihedral_subgroup_exists_rotation_of_two_reflections`, `cycleGraph_supports_rotation_of_two_reflections`, `distinguishingCount_cycleGraph_eq`, `card_segmentColorings`, `segment_supports_reflection_iff`, `card_segmentColorings_vertexReflection`, `card_segmentColorings_edgeReflection` |
| `Papers/arxiv-2403.19264/Cycles.lean` | Section 2: Lemmas 2.6–2.7, Thm. 2.8, Cor. 2.9, Ex. 2.10; Section 4 $C_{p^2}$ remark | `nSubsetDivisor`, `nSubsetDivisor_eq_primePow_prod`, `card_cycleRotColorings`, `two_mul_card_cycleOneReflColorings`, `card_cycleOneReflColorings_rat`, `distinguishingPoly_cycleGraph_odd`, `distinguishingPoly_cycleGraph_even`, `distinguishingPoly_cycleGraph_prime`, `distinguishingPoly_cycleGraph_prime_sq`, `distinguishingPoly_cycleGraph_four_expanded`, `distinguishingPoly_cycleGraph_six`, `rootMultiplicity_zero_cycleGraph_prime_sq` |
| `Papers/arxiv-2403.19264/Disconnected.lean` | Section 3: Lemmas 3.1–3.2, Cor. 3.3, Thms. 3.4–3.5, Ex. 3.6, joins/wheels/fans | `disjointCopies`, `card_aut_disjointCopies`, `nonEquivDistinguishingCount_disjointCopies`, `distinguishingPoly_disjointCopies`, `distinguishingPoly_multiDisjointUnion`, `distinguishingPoly_completeMultipartiteGraph`, `distinguishingPoly_K23`, `distinguishingPoly_K33`, `distinguishingPoly_K222`, `erratum_example_K222_factorization_counterexample`, `distinguishingPoly_join`, `distinguishingPoly_wheel`, `distinguishingPoly_fan` |
| `Papers/arxiv-2403.19264/Conclusion.lean` | Section 4: Def. 4.1, Ex. 4.2, Thm. 4.3 | `SameOrbit`, `SimilarColoring`, `similarColoring_pathGraph_three`, `similarColoring_top`, `similarColoring_of_subsingleton_aut`, `example_similarColoring_pathGraph_four`, `X_pow_card_orbits_dvd_distinguishingPoly`, `card_orbits_le_rootMultiplicity_zero_distinguishingPoly` |
| `Papers/arxiv-2403.19264.lean` | Umbrella re-export | Re-exports all six modules |

## Formalization Notes

The following minor discrepancies were found in the compiled LaTeX source
`main.tex` (`arXiv:2403.19264`). Each item is paired with a
formalized counterexample and its repaired statement under standard Lean axioms in
`namespace Papers.arxiv_2403_19264`.

1. **Equation (1.2) (`main.tex:177`, `arXiv:2403.19264`) — index typo `\phi_k(G)` instead of `\phi_i(G)`**
   - **Printed statement**: $\Phi_k(G) = \sum_{i=D(G)}^k \binom{k}{i} \phi_k(G)$.
   - **Counterexample**: For $G = K_2$ and $k = 3$, $\phi_3(K_2) = 0$ (no coloring of a 2-vertex
     graph uses all 3 colors), so the printed right-hand side evaluates to $0$, whereas
     $\Phi_3(K_2) = 3 > 0$. Formalized in
     `Papers.arxiv_2403_19264.erratum_eq_phi_phi_counterexample` (`Defs.lean`).
   - **Repair**: Replace $\phi_k(G)$ by $\phi_i(G)$ (matching Theorem 1.2 at `main.tex:206`):
     $\Phi_k(G) = \sum_{i=D(G)}^k \binom{k}{i} \phi_i(G)$. Formalized in
     `Papers.arxiv_2403_19264.nonEquivDistinguishingCount_eq_sum` (`Defs.lean`).

2. **Example 1.4(3) (`main.tex:227`, `arXiv:2403.19264`) — star $S_n$ edge case $n = 1$ and truncated expansion**
   - **Printed statement**: For the star $S_n$ on $n + 1$ vertices,
     $\mathfrak{D}_k(S_n) = k k_{(n)} = k^2(k-1)\cdots(k-n+2)$.
   - **Counterexamples**:
     - For $n = 1$, $S_1 \cong K_2$ has interchangeable center and leaf, so
       $\mathfrak{D}_k(S_1) = k(k-1) \neq k^2 = k k_{(1)}$. Formalized in
       `Papers.arxiv_2403_19264.erratum_example_star_one_counterexample` (`BasicExamples.lean`).
     - In the expanded product, $k k_{(n)} = k^2(k-1)\cdots(k-n+1)$ has degree $n + 1$, whereas
       stopping at $(k-n+2)$ drops the final factor $(k-n+1)$ (e.g., for $n = 3$,
       $k k_{(3)} = k^2(k-1)(k-2) \neq k^2(k-1)$). Formalized in
       `Papers.arxiv_2403_19264.erratum_example_star_expanded_counterexample`
       (`BasicExamples.lean`).
   - **Repair**: For $n \neq 1$, $\mathfrak{D}_k(S_n) = k k_{(n)} = k^2(k-1)\cdots(k-n+1)$
     (`Papers.arxiv_2403_19264.distinguishingPoly_starGraph`), while for $n = 1$,
     $\mathfrak{D}_k(S_1) = k(k-1)$ (`Papers.arxiv_2403_19264.distinguishingPoly_starGraph_one`).

3. **Example 3.6, third bullet (`main.tex:746`, `arXiv:2403.19264`) — extra square on `(k-2)^2` in $\mathfrak{D}_k(K_{2,2,2})$**
   - **Printed statement**:
     $\mathfrak{D}_k(K_{2,2,2}) = k(k-1)[k(k-1)-2][k(k-1)-4] = k(k-1)(k-2)^2(k+1)(k^2-k-4) = k^6-3k^5-3k^4+11k^3+2k^2-8k$.
   - **Counterexample**: The middle factored expression has degree $7$ rather than $6$; at $k = 4$,
     $\mathfrak{D}_4(K_{2,2,2}) = 960$, whereas $4(4-1)(4-2)^2(4+1)(4^2-4-4) = 1920$. Formalized in
     `Papers.arxiv_2403_19264.erratum_example_K222_factorization_counterexample`
     (`Disconnected.lean`).
   - **Repair**: Remove the stray exponent on $(k-2)$ to obtain
     $\mathfrak{D}_k(K_{2,2,2}) = k(k-1)(k-2)(k+1)(k^2-k-4) = k^6-3k^5-3k^4+11k^3+2k^2-8k$.
     Formalized in `Papers.arxiv_2403_19264.distinguishingPoly_K222` (`Disconnected.lean`).
