# On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups (`arXiv:2412.18893v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Gang Ma, Jianfeng Wang, Guang Li, and Sandi Klavžar, *On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups* (`arXiv:2412.18893v1`). Every compiled theorem, lemma, claim, figure graph, and Section 3 concrete example is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups*
- **Author(s)**: Gang Ma, Jianfeng Wang, Guang Li, Sandi Klavžar
- **Copyright**: Copyright © 2024 Gang Ma, Jianfeng Wang, Guang Li, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18893v1 (`arXiv:2412.18893v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all compiled results in `main.tex` (`arXiv:2412.18893v1`): Lemma 4, Lemma 5, Lemma 6, Theorem 2 (including Claims 1 and 2, Cases 1–4, and Claims A and B), Theorem 3 (via the exponent-scaling dihedral automorphism and Cayley graph isomorphism), the Figure 1 cubic graphs on $D_6$ and $D_7$, and the Section 3 counterexamples/examples on $D_9$, $A_4$, and $S_4$ (plus the general vertex-transitive and abelian Cayley graph background results cited in Section 1). The open research problems stated in Sections 1 and 3 (Problem 1 in Section 1 and Problems 7–9 in Section 3) are open questions rather than theorems and carry no proof obligation.

## Module Map

- `PaperLib/Combinatorics/SimpleGraph/HighlyDistanceBalanced.lean`: Paper-independent theory of `SimpleGraph.IsHighlyDistanceBalanced`, transmission balance and vertex-transitive $1$-distance balance (`SimpleGraph.IsVertexTransitive.isDistanceBalanced`, `SimpleGraph.mulCayley_isDistanceBalanced`), general Cayley reduction lemmas (`SimpleGraph.mulCayley.isHighlyDistanceBalanced_iff`, `SimpleGraph.mulCayleyMulEquivIso`), and abelian Cayley high distance balance (`SimpleGraph.mulCayley_isHighlyDistanceBalanced_of_commGroup`).
- `Papers/arxiv_2412_18893/DihedralBasic.lean`: Dihedral generators `aGen`, `bGen`, generating sets `typeOneGenSet` and `typeTwoGenSet`, connectedness, $3$-regularity, Lemma 4 (`dihedral_rot_inv_nat`, `dihedral_refl_inv`, `dihedral_refl_conj_b`), and Lemmas 5–6 (`cayleyTypeOne_adj_*`, `neighborSet_cayleyTypeOne_*`, `cayleyTypeTwo_adj_*`, `neighborSet_cayleyTypeTwo_*`).
- `Papers/arxiv_2412_18893/TypeOneDistances.lean`: Prism isomorphism $\mathrm{Cay}(D_n; S_1) \cong C_n \mathbin{\square} K_2$, induced cycle isomorphisms on $V_1$ and $V_2$, exact shortest-path distances, Claim 1 (`cayleyTypeOne_claim1`), and Claim 2 (`cayleyTypeOne_claim2`, covering Cases 1–4 and Claims A and B).
- `Papers/arxiv_2412_18893/Examples.lean`: Concrete Figure 1 graphs `fig1D6Graph` and `fig1D7Graph` and Section 3 diameter and $\ell$-distance-balance verifications for $\mathrm{Cay}(D_9; \{a^3, a^6, b, ba^2, ba^3\})$, $\mathrm{Cay}(A_4; \{(1\;2\;3), (1\;3\;2), (1\;2)(3\;4)\})$, and $\mathrm{Cay}(S_4; \{(1\;2), (2\;4), (1\;2)(3\;4)\})$.
- `Papers/arxiv_2412_18893/MainTheorems.lean`: Theorem 2 (`cayleyTypeOne_isHighlyDistanceBalanced`), the dihedral scaling automorphism and graph isomorphism (`dihedralScaleAut`, `typeOneTypeTwoIso`, `exists_typeOneTypeTwoIso`), Theorem 3 (`cayleyTypeTwo_isHighlyDistanceBalanced`), and non-vacuity / counterexample instantiations on Figure 1 and Section 3.
- `Papers/arxiv_2412_18893.lean`: Top-level export module importing all paper modules.
