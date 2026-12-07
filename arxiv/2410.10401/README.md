# Infinite Groups with Isomorphic Power Graph and Commuting Graph (`arXiv:2410.10401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of **Surbhi** and **Geetha Venkataraman**,
*"Infinite groups with isomorphic power graph and commuting graph"*, `arXiv:2410.10401v1`
(2024-10-14), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`s or extra axioms, with all paper declarations scoped inside
`namespace Papers.arxiv_2410_10401`.

## Formalization Notes

The notes below record statement and proof-step discrepancies encountered while formalizing Surbhi
and Geetha Venkataraman, *"Infinite groups with isomorphic power graph and commuting graph"*,
`arXiv:2410.10401v1` (2024-10-14; compiled source
`infinite_groups_with_isomorphic-power_and_commuting_graphs_arxiv.tex`).

### 1. Inverse Element in $\langle x_a j \rangle$ — Section 3, Lemma 5(iii) (`\label{q_infinity_prop}`, line 321)

- **Compiled source statement (`arXiv:2410.10401v1`, Section 3, lines 308–321)**:
  Inside $\mathrm{GL}(2, \mathbb{C})$, let
  $$x_a = \begin{pmatrix} a & 0 \\ 0 & a^{-1} \end{pmatrix} \quad (a \in \mathbb{C}^*), \qquad
    j = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix},$$
  and $Q_\infty = G \langle j \rangle \le \mathrm{GL}(2, \mathbb{C})$ where
  $G = \{x_a \mid a \in \mathbb{C}^*\}$. Lemma 5(iii) states:
  > *"The element $x_a j$ has order $4$ and $\langle x_a j \rangle = \{ I, -I, x_a j, x_{a^{-1}} j \}$."*

- **Note**:
  While $x_a j$ has multiplicative order $4$ for every $a \in \mathbb{C}^*$ because
  $(x_a j)^2 = -I$, its third power (and inverse) is
  $$(x_a j)^3 = (-I)(x_a j) = -x_a j =
    \begin{pmatrix} 0 & -i a \\ -i a^{-1} & 0 \end{pmatrix} = x_{-a} j,$$
  rather than
  $$x_{a^{-1}} j = \begin{pmatrix} 0 & i a^{-1} \\ i a & 0 \end{pmatrix}.$$
  Since $x_{-a} j = x_{a^{-1}} j$ holds if and only if $-a = a^{-1}$ (equivalently $a^2 = -1$, i.e.,
  $a = \pm i$), the literal set $\{ I, -I, x_a j, x_{a^{-1}} j \}$ equals $\langle x_a j \rangle$
  precisely when $a^2 = -1$, and differs from $\langle x_a j \rangle$ for all
  $a \in \mathbb{C}^* \setminus \{i, -i\}$:
  - At $a = 1 \in \mathbb{C}^*$, $x_{1^{-1}} j = x_1 j = j$, so
    $\{ I, -I, x_1 j, x_{1^{-1}} j \} = \{ I, -I, j \}$ has cardinality $3$ and omits
    $j^3 = -j = x_{-1} j \in \langle x_1 j \rangle$.
  - At $a = 2 \in \mathbb{C}^*$, $x_{2^{-1}} j \notin \langle x_2 j \rangle =
    \{ I, -I, x_2 j, x_{-2} j \}$.

- **Formalized counterexamples and amended statements (`Papers/arxiv_2410_10401/InfiniteQuaternion.lean`)**:
  - **Order $4$**: `InfiniteQuaternion.orderOf_diagElem_mul_matJ` and
    `InfiniteQuaternion.orderOf_diagElem_mul_matJ_sub`.
  - **Repaired cyclic subgroup equality** ($\langle x_a j \rangle = \{ I, -I, x_a j, x_{-a} j \}$
    for all $a \in \mathbb{C}^*$):
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_coe` and
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_coe`.
  - **Exact validity locus of the literal set** ($\langle x_a j \rangle =
    \{ I, -I, x_a j, x_{a^{-1}} j \} \iff a^2 = -1$):
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_eq_inv_set_iff` and
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_eq_inv_set_iff`.
  - **Concrete counterexamples on $\mathrm{GL}(2, \mathbb{C})$**:
    `InfiniteQuaternion.zpowers_diagElem_one_mul_matJ_ne_inv_set`,
    `InfiniteQuaternion.diagElem_neg_one_mul_matJ_mem_zpowers_one`,
    `InfiniteQuaternion.diagElem_neg_one_mul_matJ_notMem_one_inv_set`,
    `InfiniteQuaternion.ncard_diagElem_one_inv_set`,
    `InfiniteQuaternion.natCard_zpowers_diagElem_one_mul_matJ`, and
    `InfiniteQuaternion.diagElem_inv_two_mul_matJ_notMem_zpowers`.

### 2. Pointedness Condition $f(1) = 1$ in the Proof of $\mathrm{Pow}(D_{2^\infty}) \cong \mathrm{Com}(D_\infty)$ — Section 3, Unlabelled Theorem (lines 399–400)

- **Compiled source proof step (`arXiv:2410.10401v1`, Section 3, lines 399–400)**:
  In proving $\mathrm{Pow}(D_{2^\infty}) \cong \mathrm{Com}(D_\infty)$ (stated as Theorem 5 in
  Section 1, line 207, and restated as an unlabelled Theorem in Section 3,
  line 394), the proof chooses an arbitrary bijection $f : \langle r \rangle \to C$ between the
  countably infinite rotation subgroup $\langle r \rangle \le D_\infty$ and the Prüfer $2$-subgroup
  $C \le D_{2^\infty}$, extends it to $D_\infty \to D_{2^\infty}$ via $f(r^i t) = f(r^i) s$, and
  states:
  > *"Lastly, let $x = r^i t$ and $y = r^j$ for some $i, j$. Then, they are not adjacent in the
  > commuting graph of $D_\infty$ just as their images $f(r^i) s$ and $f(r^j)$ are not adjacent in
  > the power graph of $D_{2^\infty}$."*

- **Proof-step discrepancy (theorem statement unaffected)**:
  At $j = 0$, the identity element $y = r^0 = 1 \in D_\infty$ commutes with every reflection
  $x = r^i t$ in $\mathrm{Com}(D_\infty)$, whereas in $\mathrm{Pow}(D_{2^\infty})$ every reflection
  $c s$ is a maximal involution adjacent solely to the identity $1 \in C$. Thus the coset extension
  of a bijection $f : \langle r \rangle \to C$ preserves and reflects adjacency if and only if
  $f(1) = 1$; if $f(1) \neq 1$, then $r^i t$ and $r^0 = 1$ are adjacent in $\mathrm{Com}(D_\infty)$
  while $f(r^i) s$ and $f(1)$ are non-adjacent in $\mathrm{Pow}(D_{2^\infty})$. Choosing a pointed
  bijection satisfying $f(1) = 1$ repairs the proof step and establishes the theorem statement as
  written.

- **Formalized counterexample, exact criterion, and repaired proof
  (`Papers/arxiv_2410_10401/InfiniteDihedralCameron.lean`)**:
  - **Counterexample for unpointed bijections**:
    `exists_equiv_not_isGraphIso_dihedralZeroEquivLocallyDihedral`.
  - **Exact graph-isomorphism criterion** (`e 0 = 1`):
    `dihedralZeroEquivLocallyDihedral_isGraphIso_iff`.
  - **Pointed bijection and unconditional theorem proof**:
    `intEquivPruferTwoPointed`, `locallyDihedralPowerIsoDihedralZeroComm`,
    `nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph`, and
    `locallyDihedral_dihedralZero_powerGraph_iso_totalCommutingGraph_and_ne`.

## Source & Attribution

- **Title**: *Infinite groups with isomorphic power graph and commuting graph*
- **Authors**: Surbhi and Geetha Venkataraman (Dr. B. R. Ambedkar University Delhi)
- **Copyright**: Copyright © 2024 Surbhi and Geetha Venkataraman (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.10401 (`arXiv:2410.10401v1`, submitted 2024-10-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical license deed https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is provided under `CC BY 4.0` "as-is" and
  without warranties of any kind (see Section 5 of `CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2410_10401.lean` and
  `Papers/arxiv_2410_10401/*.lean`, together with this `README.md`, constitute an
  AI-generated formalization adapted from the source preprint by translating its mathematical
  definitions, statements, and proofs into Lean 4 (including the statement repair of Lemma 5(iii)
  documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, propositions, lemmas, and corollaries of the
compiled preprint `arXiv:2410.10401v1` unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero unformalized sections
(all paper declarations live inside `namespace Papers.arxiv_2410_10401`):

1. **Equality criteria in Cameron's graph hierarchy for arbitrary groups (Sections 1 & 2)**:
   - **Theorem 1**: For any group $G$, the power graph
     $\mathrm{Pow}(G)$ and enhanced power graph $\mathrm{EPow}(G)$ coincide if and only if $G$ has
     no subgroup isomorphic to $\mathbb{Z}$ or $C_p \times C_q$ for distinct primes $p \neq q$
     (`powerGraph_eq_enhancedPowerGraph_iff`), specializing on torsion groups to exclusion of
     $C_p \times C_q$ (`powerGraph_eq_enhancedPowerGraph_iff_of_isTorsion`).
   - **Theorem 2**: For any group $G$, $\mathrm{EPow}(G) =
     \mathrm{Com}(G)$ if and only if $G$ has no subgroup isomorphic to $\mathbb{Z} \times
     \mathbb{Z}$, $\mathbb{Z} \times C_p$, or $C_p \times C_p$ for a prime $p$
     (`enhancedPowerGraph_eq_totalCommutingGraph_iff`).
   - **Theorem 3**: Combining Theorems 1 and 2, $\mathrm{Pow}(G) =
     \mathrm{Com}(G)$ if and only if $G$ has no subgroup isomorphic to $\mathbb{Z}$,
     $\mathbb{Z} \times \mathbb{Z}$, $\mathbb{Z} \times C_p$, or $C_p \times C_q$ for primes $p, q$
     not necessarily distinct (`powerGraph_eq_totalCommutingGraph_iff`).
   - **Corollary 3**: For an ascending chain of subgroups $G_0 \le G_1 \le
     \cdots$ exhausting $G = \bigcup_{n \in \mathbb{N}} G_n$, both $\mathrm{Pow}(G) =
     \mathrm{EPow}(G)$ and $\mathrm{EPow}(G) = \mathrm{Com}(G)$ hold on $G$ if and only if they
     hold on every $G_i$ (`hereditary_chain_iff`).
2. **Locally quaternion group $Q_{2^\infty}$ and locally dihedral group $D_{2^\infty}$
   (Section 3)**:
   - Concrete realization of $Q_{2^\infty}$ (`LocallyQuaternionGroup`) and $D_{2^\infty}$
     (`LocallyDihedralGroup`) over the Prüfer $2$-group $C_{2^\infty}$, their ascending chains of
     generalized quaternion subgroups $Q_8 \le Q_{16} \le \cdots$ and $2$-power dihedral subgroups
     $D_8 \le D_{16} \le \cdots$, classification of all finite subgroups of $Q_{2^\infty}$
     (`finite_subgroup_locallyQuaternionGroup_dichotomy`), and group non-isomorphism
     $Q_{2^\infty} \not\cong D_{2^\infty}$
     (`not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral`).
   - **Corollary 4**: $\mathrm{Pow}(Q_{2^\infty}) = \mathrm{EPow}(Q_{2^\infty}) =
     \mathrm{Com}(Q_{2^\infty})$, while $\mathrm{EPow}(D_{2^\infty}) = \mathrm{Pow}(D_{2^\infty})
     \subsetneq \mathrm{Com}(D_{2^\infty})$.
   - **Theorem 4**: Explicit graph isomorphism
     $\mathrm{Pow}(Q_{2^\infty}) \simeq_g \mathrm{Com}(D_{2^\infty})$
     (`locallyQuaternionPowerIsoLocallyDihedralComm`), their cograph join structure
     $(K_\infty \sqcup \infty K_2) \nabla K_2$, and positive resolution of P. J. Cameron's first
     question for infinite groups (`exists_infinite_nonisomorphic_powerGraph_iso_totalCommutingGraph`).
3. **Infinite quaternion group $Q_\infty \le \mathrm{GL}(2, \mathbb{C})$ (Section 3)**:
   - Concrete $2 \times 2$ complex matrix subgroup $Q_\infty = G \langle j \rangle \le
     \mathrm{GL}(2, \mathbb{C})$ (`InfiniteQuaternion.InfiniteQuaternionGroup`).
   - **Lemma 5**: Normal form $x_a j^\alpha$ ($\alpha \in \{0, 1\}$),
     primitive root-of-unity characterization of finite order for $x_a$, order $4$ and the repaired
     cyclic subgroup $\langle x_a j \rangle = \{I, -I, x_a j, x_{-a} j\}$ (see `## Formalization Notes`),
     embeddings of all dicyclic groups $Q_{4m}$ ($m \ge 1$), and embedding of $Q_{2^\infty}$ into
     $Q_\infty$.
   - **Proposition 6**: Strict inclusions $\mathrm{Pow}(Q_\infty) \subsetneq \mathrm{EPow}(Q_\infty)
     \subsetneq \mathrm{Com}(Q_\infty)$ and explicit cograph join decompositions carrying
     $\mathrm{Com}(Q_{4n}) \simeq_g (K_{2n-2} \sqcup n K_2) \nabla K_2$ forth to the uncountable
     decomposition of $\mathrm{Com}(Q_\infty)$.
4. **Infinite dihedral group $D_\infty$ and P. J. Cameron's stronger question (Section 3)**:
   - **Corollary 7**: On the infinite dihedral group $D_\infty$ (`DihedralGroup 0`),
     $\mathrm{Pow}(D_\infty) \subsetneq \mathrm{EPow}(D_\infty) = \mathrm{Com}(D_\infty)$.
   - **Theorem 5 / Section 3 Theorem**: Graph isomorphism
     $\mathrm{Pow}(D_{2^\infty}) \simeq_g \mathrm{Com}(D_\infty)$
     (`locallyDihedralPowerIsoDihedralZeroComm`) between the non-isomorphic infinite groups
     $D_{2^\infty}$ and $D_\infty$, both satisfying $\mathrm{Pow} \neq \mathrm{Com}$, resolving
     Cameron's stronger question positively
     (`exists_nonisomorphic_groups_powerGraph_iso_totalCommutingGraph_both_ne`).

## Module Guide

| Paper Section / Results | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Re-export umbrella | `Papers/arxiv_2410_10401.lean` | Top-level entry point exporting all formalization modules |
| Sections 1 & 2: Theorems 1–3, Corollary 3 | `Papers/arxiv_2410_10401/HierarchyEquality.lean` | Subgroup-avoidance criteria for $\mathrm{Pow} = \mathrm{EPow}$, $\mathrm{EPow} = \mathrm{Com}$, $\mathrm{Pow} = \mathrm{Com}$, and ascending-chain permanence |
| Section 3: $Q_{2^\infty}$, $D_{2^\infty}$, chains, finite subgroups | `Papers/arxiv_2410_10401/Groups.lean` | Constructions over $C_{2^\infty}$, ascending $Q_{2^{n+3}}$/$D_{2^{n+3}}$ chains, and finite-subgroup dichotomy of $Q_{2^\infty}$ |
| Section 3: $Q_\infty \le \mathrm{GL}(2, \mathbb{C})$, Lemma 5 | `Papers/arxiv_2410_10401/InfiniteQuaternion.lean` | Matrix realization $Q_\infty = G\langle j \rangle$ and all five parts of Lemma 5 (with counterexamples for Lemma 5(iii)) |
| Section 3: Corollary 4, Theorem 4 | `Papers/arxiv_2410_10401/LocallyQuaternionDihedral.lean` | Graph hierarchies of $Q_{2^\infty}$ and $D_{2^\infty}$, explicit isomorphism $\mathrm{Pow}(Q_{2^\infty}) \simeq_g \mathrm{Com}(D_{2^\infty})$, and join decomposition |
| Section 3: Proposition 6 | `Papers/arxiv_2410_10401/InfiniteQuaternionGraphs.lean` | Strict hierarchy $\mathrm{Pow}(Q_\infty) < \mathrm{EPow}(Q_\infty) < \mathrm{Com}(Q_\infty)$ and commuting-graph join decompositions of $Q_{4n}$ and $Q_\infty$ |
| Section 1 Theorem 5 & Section 3: Corollary 7, final Theorem | `Papers/arxiv_2410_10401/InfiniteDihedralCameron.lean` | Hierarchy of $D_\infty$, $\mathrm{Pow}(D_{2^\infty}) \simeq_g \mathrm{Com}(D_\infty)$, pointed-bijection criterion, and Cameron's stronger question |

Supporting reusable infrastructure developed for this formalization lives in
`PaperLib/GroupTheory/PowerGraph/Commuting.lean` (`Group.totalCommutingGraph` and subgroup
induced isomorphisms) and `PaperLib/GroupTheory/SpecificGroups/GeneralizedDicyclic.lean`
(`GeneralizedDicyclic`). Statement and proof-step discrepancies are documented in
`## Formalization Notes`.
