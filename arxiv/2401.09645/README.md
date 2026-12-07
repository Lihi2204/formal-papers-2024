# The Conjugacy Diameters of Non-Abelian Finite $p$-Groups with Cyclic Maximal Subgroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization in Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Fawaz Aseeri and Julian Kaspczyk, *The conjugacy diameters of
non-abelian finite $p$-groups with cyclic maximal subgroups* (`arXiv:2401.09645v1`). No custom
axioms, megatheorems, or open-conjecture hypotheses are used.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *The conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal
  subgroups*
- **Authors**: Fawaz Aseeri and Julian Kaspczyk
- **Copyright**: Copyright © 2024 Fawaz Aseeri and Julian Kaspczyk (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2401.09645 (formalized version: `arXiv:2401.09645v1`,
  submitted 17 January 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed on an "as-is" and "as-available"
  basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2401_09645.lean` and
  `Papers/arxiv_2401_09645/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2401.09645v1`, translating and formalizing its
  definitions, lemmas, remarks, and theorems in Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope & Main Results

For a group $G$ and a normally generating subset $S \subseteq G$, the conjugation word length
$\|g\|_S \in \mathbb{N}$ of $g \in G$ is the minimal word length needed to express $g$ as a product
of elements of $\mathrm{Conj}_G(S^{\pm 1}) = \{h^{-1} s h \mid h \in G,\ s \in S \text{ or } s^{-1}
\in S\}$. The diameter with respect to $S$ is $\|G\|_S = \sup_{g \in G} \|g\|_S \in \mathbb{N} \cup
\{\infty\}$, and the conjugacy diameter $\Delta(G)$ is the supremum of $\|G\|_S$ over all finite
normally generating subsets $S \in \Gamma(G)$.

All results in Sections 1–6 of `arXiv:2401.09645v1` are formalized inside
`namespace Papers.arxiv_2401_09645` on canonical group carriers (`DihedralGroup`,
`SemidihedralGroup`, `QuaternionGroup`, and `ModularMaximalCyclicGroup`):

1. **Dihedral groups** (`Dihedral.conjugacyDiameter_eq`, `Dihedral.conjugacyDiameter_zero_eq`,
   `Dihedral.conjugacyDiameter_zero_le_four`):
   - For $n \ge 3$, $\Delta(D_{2n}) = 2$ when $n$ is odd or $n = 4$, and $\Delta(D_{2n}) = 3$ when
     $n \ge 6$ is even.
   - For the infinite dihedral group $D_\infty = \mathrm{DihedralGroup}\ 0$, $\Delta(D_\infty) = 3 \le 4$.
2. **Classification and pairwise non-isomorphism** (`nonempty_mulEquiv_of_card_cyclic_pred`,
   `twoGroupCyclicMaximalFamily_pairwise_nonisomorphic`):
   - Every non-abelian group $P$ of prime-power order $p^n$ containing a cyclic subgroup of order
     $p^{n - 1}$ satisfies $n \ge 3$ and is isomorphic to $D_8$ or $Q_3$ when $(p, n) = (2, 3)$; to
     $M_n(2)$, $D_{2^n}$, $Q_n$, or $SD_n$ when $p = 2$ and $n > 3$; and to $M_n(p)$ when $p$ is
     odd, with no two of these canonical groups isomorphic.
3. **Semidihedral $2$-groups** (`Semidihedral.conjugacyDiameter_ofOrderTwoPow`):
   - For $n \ge 4$, $\Delta(SD_n) = 2$ if $n = 4$ and $\Delta(SD_n) = 3$ if $n \ge 5$.
4. **Generalized quaternion groups** (`Quaternion.conjugacyDiameter_ofOrderTwoPow`):
   - For $n \ge 3$, $\Delta(Q_n) = 2$ if $n = 3$ and $\Delta(Q_n) = 3$ if $n \ge 4$.
5. **Modular $p$-groups** (`Modular.conjugacyDiameter_eq`):
   - For $p = 2$ and $n \ge 4$, $\Delta(M_n(2)) = 2^{n - 3} + 1$.
   - For an odd prime $p$ and $n \ge 3$, $\Delta(M_n(p)) = \frac{p^{n - 2} + p - 2}{2}$.
6. **Complete classification synthesis** (`conjugacyDiameter_of_card_cyclic_pred`):
   - Combines Gorenstein's classification with the four family formulas above to determine the
     isomorphism class and exact conjugacy diameter $\Delta(P)$ of every non-abelian finite
     $p$-group $P$ containing a cyclic maximal subgroup.

## Module Structure

| Module | Source Coverage (`arXiv:2401.09645v1`) | Description |
|:--- |:--- |:--- |
| `PaperLib/GroupTheory/GeometricGroupTheory/ConjugacyDiameter.lean` | §1.1, §2 Def. 2.1 & Lem. 2.2 | Conjugation-invariant group norms, normal generation, `conjSymm`, `conjBall`, `conjLength`, $\Delta_n(G)$, $\Delta(G)$, and boundedness equivalences |
| `PaperLib/GroupTheory/PGroup/OddCyclicMaximalExt.lean` | §1.2 Thm. 1.3, §2 Lem. 2.13 & Lem. 2.17 | Universal recognition for `SplitMetacyclicGroup`, Gorenstein's classification across all primes $p$, and Frattini/complement structure of modular $p$-groups |
| `Papers/arxiv_2401_09645/Defs.lean` | §1.2 Def. 1.2 & Thm. 1.3, §2 Def. 2.1 & Lem. 2.2 | Conjugation-ball recalls (`conjBallOf`, `conjBallOf_mul`), order-indexed abbreviations $SD_n, Q_n, M_n(p)$, Gorenstein specialization, and pairwise non-isomorphism |
| `Papers/arxiv_2401_09645/TwoGroupGenerators.lean` | §2 Def. 2.3 (i)–(ii) | Standard generator pairs for $SD_n$ and $Q_n$ with recognition isomorphisms and coset normal forms |
| `Papers/arxiv_2401_09645/ModularGenerators.lean` | §2 Def. 2.3 (iii) | Standard generator pairs for $M_n(p)$ with recognition isomorphisms and normal forms |
| `Papers/arxiv_2401_09645/Dihedral.lean` | §1.2 Thm. 1.1 & $D_\infty$ bound | Exact conjugacy diameters of finite dihedral groups $D_{2n}$ ($n \ge 3$) and of $D_\infty$ |
| `Papers/arxiv_2401_09645/SemidihedralStructure.lean` | §2 (`SD_n` part) | Multiplication/parity identities, normal subgroups, conjugacy classes, $2$-generator reduction, and $\Delta_2(SD_n) = \Delta(SD_n)$ |
| `Papers/arxiv_2401_09645/Semidihedral.lean` | §1.2 Thm. 1.4, §3 | Intermediate diameters on $S_1, S_2, S_3$ and $\Delta(SD_n)$ |
| `Papers/arxiv_2401_09645/QuaternionStructure.lean` | §2 (`Q_n` part) | Conjugation/product laws, normal subgroups, conjugacy classes, and $2$-generator reduction |
| `Papers/arxiv_2401_09645/Quaternion.lean` | §1.2 Thm. 1.5, §2, §4 | Intermediate diameters on $S_1, S_2, S_3$, $\Delta_2(Q_n) = \Delta(Q_n)$, and $\Delta(Q_n)$ |
| `Papers/arxiv_2401_09645/ModularStructure.lean` | §2 (`M_n(p)` part) | Center/Frattini and maximal cyclic subgroup structure, power formulas, standard generator extraction, $\Delta_2(M_n(p)) = \Delta(M_n(p))$, and conjugacy classes |
| `Papers/arxiv_2401_09645/Modular.lean` | §1.2 Thm. 1.6, §5 | Word-length upper/lower bounds and $\Delta(M_n(p))$ |
| `Papers/arxiv_2401_09645/Classification.lean` | §1.2, §6 | Full synthesis determining $\Delta(P)$ for every non-abelian finite $p$-group $P$ with a cyclic maximal subgroup, plus intended-domain witnesses |
| `Papers/arxiv_2401_09645.lean` | All sections (§1–§6) | Paper umbrella re-exporting all modules above |
