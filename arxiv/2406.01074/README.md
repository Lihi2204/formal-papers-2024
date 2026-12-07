# Classification of generalized Alexander quandles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akihiro Higashitani, Seiichi Kamada, Jin Kosaka, and Hirotake Kurihara, *Classification of generalized Alexander quandles*.

## Formalization Notes

Source: *Classification of generalized Alexander quandles* (`arXiv:2406.01074v1`, 2024-06-03).

None.

## Source & Attribution

- **Title**: *Classification of generalized Alexander quandles*
- **Author(s)**: Akihiro Higashitani, Seiichi Kamada, Jin Kosaka, Hirotake Kurihara
- **Source**: https://arxiv.org/abs/2406.01074v1 (`arXiv:2406.01074v1`, dated 2024-06-03)
- **Copyright**: Copyright © 2024 the authors (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, legalcode at https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All formalized theorems compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - **Preliminaries (Section 2)**: right-action quandle axioms `(Q1)`–`(Q3)`, quandle triplets $Q(G, H, \psi)$ (`Quandle.JoyceCoset`), generalized Alexander quandles $Q(G, \psi)$ identified canonically with `Quandle.JoyceCoset (⊥ : Subgroup G) ψ` and `Quandle.GenAlexander G ψ`, explicit word characterizations of $\mathrm{Inn}(Q)$, orbit decomposition into homogeneous subquandles, basepoint-preserving homogeneity isomorphisms (Remark 2.1), fixed-point subgroups $\mathrm{Fix}(\psi, G)$, and isomorphism classes $\mathcal{Q}(G)$ (Problem 2.1).
  - **Inner orbit subgroup and previous characterizations (Section 3)**: `P(Q)` as a subquandle and normal subgroup of $G$ (Proposition 3.1), structural properties (i)–(iv) of basepoint-preserving quandle isomorphisms without finiteness assumptions (Theorem 3.1 and Remark 3.1), conjugacy invariance (Proposition 3.2), properties `(P1)` and `(P2)` and their isomorphism invariance, and the finite characterization under `(P1)` and `(P2)` (Theorem 3.2).
  - **Main classification theorem (Theorem 1.1 & Section 4)**: general characterization of quandle isomorphism $Q(G, \psi) \cong Q(G', \psi')$ for arbitrary (not necessarily finite) groups via $\psi$-equivariant isomorphisms $h : P \xrightarrow{\sim} P'$ and compatible coset representative bijections $k : A \to A'$.
  - **Order-16 case and power quandles (Section 5.2 & Remark 5.1)**: construction of $Q_8 \times \mathbb{Z}/2\mathbb{Z}$ and $Q_8 \rtimes_\sigma \mathbb{Z}/2\mathbb{Z}$ (proved non-isomorphic of order $16$), order-$3$ and order-$6$ automorphisms $\psi_1, \psi_1', \psi_2, \psi_2'$, proof that `P = Q₈ × {1}`, failure of `(P2)`, proofs that $Q_1 \cong Q_1'$, $Q_2 \cong Q_2'$, and $Q_1 \not\cong Q_2$, and the $n$-th power quandle $Q^{(n)}$ with $Q_2^{(2)} \cong Q_1$ and $Q_2'^{(2)} \cong Q_1'$.
  - **Isomorphism classes of order $n$ (Section 5 & Section 5.3)**: formal definition and finiteness of $\mathcal{Q}_{\mathrm{GAQ}}(n)$ (`Papers.arxiv_2406_01074.GAQOfOrder n`), universality over arbitrary groups of order $n$, and exact values for $n = 0, 1, 4$ and all prime orders $p$ ($|\mathcal{Q}_{\mathrm{GAQ}}(p)| = p - 1$, covering $p = 2, 3, 5, 7, 11, 13, 127$ in Section 5.1 and Table 1).
- **Scope boundaries (unformalized parts)**:
  - The exhaustive computer enumeration of $|\mathcal{Q}_{\mathrm{GAQ}}(n)|$ for composite $n \le 127$ ($n \neq 4$) in Table 1 (Section 5.3), performed in the preprint using `GAP`, `SmallGrp`, and `Rig`, is not replicated in Lean.
  - The prior-work summary in Section 5.1 ($n \le 15$: cited `[HK2022]` results for $|G| = 2p, p^2$, cyclic $2n$ realized via dihedral groups, and composite orders $n \in \{6, 8, 9, 10, 12, 14, 15\}$) is not formalized beyond $n = 1$, $n = 4$, and prime $p$.

## Modules & Source Correspondence

| Module | Source section / labels | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_01074/Preliminaries.lean` | §2, Remark 2.1, Prop. 3.2 | `Papers.arxiv_2406_01074.gaqOp`, `Papers.arxiv_2406_01074.joyceCosetBotEquiv`, `Papers.arxiv_2406_01074.joyceCosetBotEquivGenAlexander`, `Papers.arxiv_2406_01074.mem_innerAutSubgroup_iff_word`, `Papers.arxiv_2406_01074.isHomogeneous_exists_equiv_at`, `Papers.arxiv_2406_01074.joyceCosetBot_equiv_of_isConj`, `Papers.arxiv_2406_01074.fixSubgroup` |
| `Papers/arxiv_2406_01074/InnerOrbit.lean` | §3 (Prop. 3.1, Thm. 3.1, Rem. 3.1, `(P1)`/`(P2)`) | `Papers.arxiv_2406_01074.innerOrbitSubquandle`, `Papers.arxiv_2406_01074.innerOrbitSubgroup`, `Papers.arxiv_2406_01074.innerOrbitSubgroup_normal`, `Papers.arxiv_2406_01074.equivUnderlying_map_aut`, `Papers.arxiv_2406_01074.restrictInnerOrbitMulEquiv`, `Papers.arxiv_2406_01074.restrictInnerOrbitQuandleEquiv`, `Papers.arxiv_2406_01074.HasP1`, `Papers.arxiv_2406_01074.HasP2`, `Papers.arxiv_2406_01074.hasP1_congr`, `Papers.arxiv_2406_01074.hasP2_congr` |
| `Papers/arxiv_2406_01074/MainTheorem.lean` | §1.2 (Thm. 1.1), §4, §3 (Thm. 3.2) | `Papers.arxiv_2406_01074.equivOfInnerOrbitIso`, `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff`, `Papers.arxiv_2406_01074.genAlexander_equiv_iff`, `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff_of_hasP1_hasP2` |
| `Papers/arxiv_2406_01074/OrderSixteen.lean` | §5.2 ($n = 16$), Remark 5.1 (`Q^{(n)}`) | `Papers.arxiv_2406_01074.G16Direct`, `Papers.arxiv_2406_01074.G16Semidirect`, `Papers.arxiv_2406_01074.isEmpty_g16Direct_mulEquiv_g16Semidirect`, `Papers.arxiv_2406_01074.not_hasP2_psi1Direct`, `Papers.arxiv_2406_01074.q1_equiv_q1'`, `Papers.arxiv_2406_01074.q2_equiv_q2'`, `Papers.arxiv_2406_01074.isEmpty_q1_equiv_q2`, `Papers.arxiv_2406_01074.PowerQuandle`, `Papers.arxiv_2406_01074.powerTwo_q2_equiv_q1`, `Papers.arxiv_2406_01074.powerTwo_q2'_equiv_q1'` |
| `Papers/arxiv_2406_01074/SmallOrders.lean` | §2.4 (Prob. 2.1), §5, §5.3 (Table 1, $n = 0, 1, 4$, prime $p$) | `Papers.arxiv_2406_01074.GenAlexClasses`, `Papers.arxiv_2406_01074.GAQOfOrder`, `Papers.arxiv_2406_01074.exists_finGroupAut_equiv`, `Papers.arxiv_2406_01074.natCard_gaqOfOrder_one`, `Papers.arxiv_2406_01074.natCard_gaqOfOrder_prime`, `Papers.arxiv_2406_01074.joyceCosetBot_c4Inv_equiv_v4Swap`, `Papers.arxiv_2406_01074.natCard_gaqOfOrder_four` |
| `Papers/arxiv_2406_01074.lean` | Paper umbrella | Re-exports all five modules above |

## Building

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2406_01074
```
