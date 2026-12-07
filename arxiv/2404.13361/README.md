# Induced Orthogonality in Semilattices with 0 and in Pseudocomplemented Lattices and Posets (`arXiv:2404.13361`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, example, remark, lemma, theorem, and corollary in Ivan Chajda, Miroslav Kolařík, and Helmut Länger, *Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*, `main.tex` (`arXiv:2404.13361`), proven entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two statement discrepancies appear in the compiled LaTeX source `main.tex` (`arXiv:2404.13361`, *Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*). Both are minor local issues whose repairs leave all downstream theorems in the paper intact.

### 1. Intersection with Polar for Subsets Omitting `0` (`main.tex:112`, `rem1`; repeated `main.tex:584`)

- **Compiled statement**: Remark `\ref{rem1}` (`main.tex:112`) states "$A \cap A^\perp = \{0\}$ for all $A \subseteq S$", and the proof of Theorem `\ref{th4}` (`main.tex:584`) repeats "$A \cap A^\perp = \{0\}$ for all $A \subseteq P$".
- **Note**: Whenever $0 \notin A$ (for instance $A = \emptyset$, or $A = \{1\}$ in any nontrivial bounded poset or meet-semilattice with $0$), $0 \notin A \cap A^\perp$; hence $A \cap A^\perp = \emptyset \ne \{0\}$.
- **Formalized counterexamples and adjusted formulation** (`Papers/arxiv_2404_13361/Semilattices.lean`, `Papers/arxiv_2404_13361/Defs.lean`, under standard Lean axioms):
  - `Papers.arxiv_2404_13361.rem1_inter_polar_empty_ne`: proves $(\emptyset : \mathrm{Set}\;\alpha) \cap \mathrm{orthoPolar}\;\emptyset \ne \{\bot\}$ for every partial order with $\bot$.
  - `Papers.arxiv_2404_13361.rem1_inter_polar_singleton_top_ne`: proves $\{\top\} \cap \mathrm{orthoPolar}\;\{\top\} \ne \{\bot\}$ for every nontrivial bounded partial order.
  - `Papers.arxiv_2404_13361.rem1_inter_polar_eq_empty_of_bot_not_mem`: proves $A \cap \mathrm{orthoPolar}\;A = \emptyset$ whenever $\bot \notin A$.
  - `Papers.arxiv_2404_13361.inter_orthoPolar_subset_singleton_bot` (`Defs.lean`) and `Papers.arxiv_2404_13361.rem1_inter_polar_iff_bot_mem` (`Semilattices.lean`): adjusted formulation establishing $A \cap A^\perp \subseteq \{0\}$ in general and $A \cap A^\perp = \{0\} \iff 0 \in A$. Because every closed subset contains $0$ (`inter_orthoPolar_eq_singleton_bot_of_isClosed`), Lemma `\ref{lem3}` and Theorem `\ref{th4}` hold unchanged.

### 2. Infima in the Skeleton $P^*$ Automatically Coincide with Infima in $P$ (`main.tex:682`)

- **Compiled statement**: In the prose preceding the polar-representation lemma (`main.tex:682`), the paper claims: *"if $(P^*,\le)$ forms a complete lattice, $A\subseteq P^*$ and $a$ denotes the infimum of $A$ in $(P^*,\le)$ then there may exist some lower bound $b$ of $A$ in $(P,\le)$ satisfying $b\not\le a$. In such a case, the infimum of $A$ in the whole poset $(P,\le)$ either does not exists or it differs from $a$."* On that basis, the Lemma (`main.tex:684`), Corollary `\ref{cor2}` (`main.tex:696`), and Theorem (`main.tex:702`) add the hypothesis that for every $B \subseteq P^*$, the infimum of $B$ in $(P, \le)$ exists and coincides with its infimum in $(P^*, \le)$.
- **Note**: In any pseudocomplemented poset $(P, \le, {}^*, 0, 1)$, if $b \in P$ is any lower bound of $A \subseteq P^*$ in $P$, monotonicity of $x \mapsto x^{**}$ yields $b^{**} \le x^{**} = x$ for every $x \in A$. Since $b^{**} \in P^*$, $b^{**}$ is already a lower bound of $A$ in $(P^*, \le)$, forcing $b \le b^{**} \le a$. Hence no such $b \not\le a$ can exist, $a$ is automatically the infimum of $A$ in $(P, \le)$, and the extra infimum-coincidence hypothesis in `main.tex:684–709` is redundant.
- **Formalized refutation, non-vacuity witness, and strengthened results** (`Papers/arxiv_2404_13361/PseudocomplementedPosets.lean`, under standard Lean axioms):
  - `Papers.arxiv_2404_13361.isGLB_of_isGLB_skeleton`: proves for every pseudocomplemented poset $P$ that any skeleton infimum $\mathrm{IsGLB}\;A\;a$ yields $b \le a$ for all $b \in \mathrm{lowerBounds}\;A$ in $P$ and $\mathrm{IsGLB}\;A\;a$ in $P$.
  - `Papers.arxiv_2404_13361.main_tex_682_erratum_disproof`: formal refutation under standard Lean axioms showing no such `(P, A, a, b)` exists.
  - `Papers.arxiv_2404_13361.poset_completeSkeleton_nonempty`: non-vacuity witness on `Ex2Poset` verifying that non-lattice bounded pseudocomplemented posets with complete skeletons exist.
  - Both the sharpened formulations omitting the redundant coincidence assumption (`exists_elemPolar_eq_orthoPolar_of_completeSkeleton`, `cor2_generalized`, `th_L702_equiv_generalized`, `th_L702_completeBooleanAlgebra_generalized`) and the literal formulations (`lemma_L684_literal`, `cor2_literal`, `th_L702_literal`) are proved.

## Source & Attribution

- **Title**: *Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*
- **Author(s)**: Ivan Chajda, Miroslav Kolařík, Helmut Länger
- **Copyright**: Copyright © 2025 Ivan Chajda, Miroslav Kolařík, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13361 (`arXiv:2404.13361v1`); DOI: https://doi.org/10.1007/s11083-025-09696-y; Order (Rank #210)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, isomorphism, and counterexample in `Papers.arxiv_2404_13361` depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` placeholders.
- **Discrepancies documented in `## Formalization Notes`**: Two local statement discrepancies in `main.tex` are formally refuted and repaired while keeping all downstream theorems intact:
  1. `main.tex:112` (`rem1`, repeated at `main.tex:584`): $A \cap A^\perp = \{0\}$ requires $0 \in A$ (counterexamples for $A = \emptyset$ and $A = \{1\}$, adjusted formulation $A \cap A^\perp = \{0\} \iff 0 \in A$).
  2. `main.tex:682` (Section 4 prose): every infimum in $(P^*, \le)$ is automatically an infimum in $(P, \le)$, refuting the claimed pathological lower bound and making the extra coincidence hypothesis in `main.tex:684–709` redundant; both generalized and literal statements are proved.

## Module Architecture

| Module | Contents & Source Mapping |
|:--- |:--- |
| `Papers/arxiv_2404_13361.lean` | Public umbrella exporting all five paper modules |
| `Papers/arxiv_2404_13361/Defs.lean` | Orthogonality (`Disjoint`), `orthoPolar`, `elemPolar`, `orthoClosure`, `OrthogonalityClosed` (`CompleteLattice`, `Ortholattice`, `CompleteOrtholattice`), `IsPseudocomplemented`, and `Skeleton` (`main.tex` L86–128, L306–331) |
| `Papers/arxiv_2404_13361/Semilattices.lean` | Section 2 (`main.tex` L82–302): `rem1` Galois connection, least `sInter`-closure system, `A ∩ A^\perp = {0}` formalization note/repair, `lem3`, `Ex1Lattice` (Figs. 1–2), `th1`, Corollary on `ModularM A` / `ModularM (Fin n)` / `Set A` / `CompleteAtomicBooleanAlgebra`, product theorem, and $\mathbf{M}_n \times \mathbf{2}^m$ corollary |
| `Papers/arxiv_2404_13361/PseudocomplementedLattices.lean` | Section 3 (`main.tex` L304–586): `lem1`, `cor1`, Glivenko theorem (`th3`) and join remark, `lem2`, `th2`, `TopologicalSpace.Opens ℝ`, `Set.FiniteOrCofinite ℕ+`, `Order.Pentagon` (Figs. 4–5), `ExL3` (Figs. 6–7), and `th4` |
| `Papers/arxiv_2404_13361/PseudocomplementedPosets.lean` | Section 4 part 1 (`main.tex` L587–842): `Ex2Poset` (Figs. 8–9), poset Glivenko theorem (`th5`), `main.tex:682` disproof and non-vacuity witness, generalized and literal Lemma (`L684`), `cor2` (`L696`), Theorem (`L702`), and `Ex3Poset` with its 16-element Boolean algebra of closed subsets (Figs. 10–11) |
| `Papers/arxiv_2404_13361/ForbiddenConfigs.lean` | Section 4 part 2 (`main.tex` L844–928): maximal lower bounds under ACC (`WellFoundedGT`), `Fig12Config` characterization theorem, `fig12ConfigEx3` embedding in Fig. 10, `Fig13Config` projection, and Fig. 13 corollary |

## Main Declaration Correspondence

All declarations live in `namespace Papers.arxiv_2404_13361`.

- **Section 2 (`Semilattices.lean`)**:
  - `rem1` (`main.tex:98–113`): `gc_orthoPolar`, `isClosed_setOf_eq_sInter`, `rem1_inter_polar_empty_ne`, `rem1_inter_polar_singleton_top_ne`, `rem1_inter_polar_iff_bot_mem`
  - `lem3` (`main.tex:117–128`): `lem3_completeOrtholattice`, `lem3_iSup_eq_closure`, `lem3_coe_iInf`
  - `ex1` (`main.tex:141–215`, Figs. 1–2): `Ex1Lattice`, `ex1_elemPolar_*`, `ex1ClosedEquivCube`
  - `th1` (`main.tex:247–265`): `th1Equiv`, `completeAtomicBooleanAlgebraOfIsAtomic`
  - Corollary (`main.tex:269–277`): `cor_modularM`, `cor_modularM_fin`, `cor_powerset`, `cor_completeAtomicBooleanAlgebra`
  - Product Theorem & Corollary (`main.tex:283–302`): `prod_orthoPolar_eq_pi`, `prodOrtholatticeEquiv`, `binaryProdOrtholatticeEquiv`, `cor_modularM_prod_powerset_finSum`
- **Section 3 (`PseudocomplementedLattices.lean`)**:
  - `lem1` (`main.tex:334–352`): `isGLB_compl_image_of_isLUB`, `orthoPolar_eq_elemPolar_of_isLUB`
  - `cor1` (`main.tex:356–366`): `cor1_closeds_eq_range_elemPolar`
  - `th3` & Remark (`main.tex:370–384`): `Skeleton.semilatticeInf`, `Skeleton.booleanAlgebraOfSemilatticeInf'`, `th3_skeleton_sup_eq_ofCompl_sup`
  - `lem2` (`main.tex:388–394`): `lem2_elemPolar_compl`
  - `th2` (`main.tex:398–404`): `th2Equiv`, `th2CompleteBooleanAlgebra`
  - Examples (`main.tex:408–562`, Figs. 4–7): `opensReal_compl_eq_sSup`, `opensReal_not_isAtomic`, `opensRealClosedBooleanAlgebra`, `finiteOrCofinite_isAtom_iff`, `finiteOrCofinite_pnat_isAtomic`, `finiteOrCofinite_pnat_not_complete`, `finiteOrCofinite_pnat_not_exists_completeLattice`, `finiteOrCofiniteClosedEquiv`, `pentagon_isPseudocomplemented`, `pentagonClosedEquiv`, `ExL3`, `exL3ClosedEquiv`
  - `th4` (`main.tex:566–585`): `th4_completeOrtholattice`, `th4_disjoint_iff`
- **Section 4 (`PseudocomplementedPosets.lean`, `ForbiddenConfigs.lean`)**:
  - `ex2` (`main.tex:591–656`, Figs. 8–9): `Ex2Poset`, `ex2_not_exists_inf_de`, `ex2_not_exists_sup_ab`, `ex2ClosedEquiv`
  - `th5` (`main.tex:662–680`): `Skeleton.booleanAlgebraOfSemilatticeInf`, `th5_sup_eq`
  - `L682–709`: `isGLB_of_isGLB_skeleton`, `main_tex_682_erratum_disproof`, `poset_completeSkeleton_nonempty`, `exists_elemPolar_eq_orthoPolar_of_completeSkeleton`, `lemma_L684_literal`, `cor2_generalized`, `cor2_literal`, `th_L702_equiv_generalized`, `th_L702_completeBooleanAlgebra_generalized`, `th_L702_literal`
  - `ex3` & 16-element Boolean algebra (`main.tex:713–842`, Figs. 10–11): `Ex3Poset`, `ex3_not_exists_inf_ef`, `ex3_not_exists_sup_ab`, `ex3ClosedEquiv`, `ex3_card_closed`, `ex3_closed_classification`
  - Forbidden Fig. 12 Theorem (`main.tex:846–896`): `Fig12Config`, `isEmpty_fig12Config_of_forall_exists_isGLB`, `nonempty_fig12Config_of_not_forall_exists_isGLB`, `skeleton_semilatticeInf_iff_isEmpty_fig12Config`, `exists_semilatticeInf_skeleton_iff_isEmpty_fig12Config`
  - Fig. 12 in Fig. 10 (`main.tex:898`): `fig12ConfigEx3`
  - Forbidden Fig. 13 Corollary (`main.tex:900–928`): `Fig13Config`, `Fig12Config.toFig13Config`, `nonempty_fig13Config_of_not_forall_exists_isGLB`, `nonempty_fig13Config_of_not_exists_semilatticeInf`
