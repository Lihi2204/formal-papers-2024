# Weak $G$-Identities for the Pair $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ (`arXiv:2402.13986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two repairable statement discrepancies identified while formalizing Ramon
Códamo and Plamen Koshlukov, *WEAK $G$-IDENTITIES FOR THE PAIR $(M_2(\mathbb{C}),
sl_2(\mathbb{C}))$*, `arXiv:2402.13986v1` (`main.tex`, DOI
`10.1007/s10468-024-10309-2`). Both discrepancies are local to stated preliminary items and leave
all downstream weak $G$-identity basis theorems intact. Every counterexample and amended theorem
below is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Homogeneous-Element Condition in Action–Grading Duality (Theorem 2)

- **Location**: `main.tex`, lines 103–105 (Theorem 2,
  `arXiv:2402.13986v1`, citing Giambruno–Mishchenko–Zaicev).
- **Source statement**:
  > "An element $a\in A$ is homogeneous in the $G$-grading if and only if $a$ is an eigenvector for
  > some $\chi \in \wh{G}$."
- **Mathematical note**: Because the trivial character $\chi = 1 \in \widehat{G}$ maps to the
  identity automorphism on $A$, every element $a \in A$ is trivially an eigenvector for $\chi = 1$
  with eigenvalue $1$, whether or not $a$ is homogeneous. The equivalence requires $a$ to be a
  common eigenvector for **all** $\chi \in \widehat{G}$ (and dually, under the character grading
  induced by a finite abelian group action $G \to \mathrm{Aut}(A)$, an element is homogeneous if
  and only if it is a common eigenvector for **all** $g \in G$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2402_13986.dualidade1_some_chi_counterexample`
    ([`Preliminaries.lean`](Papers/arxiv_2402_13986/Preliminaries.lean)): for $M_2(\mathbb{C})$ equipped with its natural
    $\mathbb{Z}_2$-grading `natZ2Grading ℂ`, the non-homogeneous matrix $M = I + e_{12}$ satisfies
    `GradedAlgebra.charAction ℂ (natZ2Grading ℂ) 1 M = 1 • M`, yet
    `¬ SetLike.IsHomogeneousElem (natZ2Grading ℂ) M`.
  - `Papers.arxiv_2402_13986.dualidade1_charGrading_some_g_counterexample`
    ([`Preliminaries.lean`](Papers/arxiv_2402_13986/Preliminaries.lean)): dually, under Berele's $\mathbb{Z}_2$-action
    `z2BereleAction`, $M = I + e_{12}$ is an eigenvector for $g = 1 \in \mathbb{Z}_2$, yet is not
    homogeneous in `Algebra.charGrading ℂ z2BereleAction`.
- **Adjusted formulation and downstream compatibility**:
  - `Papers.arxiv_2402_13986.isHomogeneous_elem_iff_common_eigenvector_complex` and
    `Papers.arxiv_2402_13986.isHomogeneousElem_charGrading_iff_common_eigenvector_complex`
    ([`Preliminaries.lean`](Papers/arxiv_2402_13986/Preliminaries.lean)) state and prove the corrected equivalences with
    universal quantification `∀ χ : G →* ℂˣ` and `∀ g : G`.
  - All downstream duality results (`isHomogeneous_submodule_iff_invariant_complex`,
    `isGEquivariant_iff_isGradedHom_complex`, `freeGAlgebra_existsUnique_gradedAlgHom`,
    `gTIdeal_eq_comap_gradedTIdeal_complex`, `freeGPair_existsUnique_gradedPairHom`,
    `weakGTIdeal_eq_comap_weakGradedTIdeal_complex`) hold cleanly on the amended formulation.

---

### 2. Degree-$1$ Central Idempotents in $\mathbb{C}D_{2m}$ (Section 3)

- **Location**: `main.tex`, lines 258–269 (specifically items `(c)`
  and `(d)` at lines 264–265, `arXiv:2402.13986v1`).
- **Source statement**: For $n = 2m$, the Wedderburn decomposition of $\mathbb{C}D_n$ lists the
  four $1$-dimensional central idempotents as:
  - `(a)` $\frac{1}{2}(1 + h)e_0$,
  - `(b)` $\frac{1}{2}(1 - h)e_0$,
  - `(c)` $\frac{1}{2}(1 - h)(1 + e_0)$,
  - `(d)` $\frac{1}{2}(1 + h)(1 - e_0)$.
- **Mathematical note**: In $\mathbb{C}D_{2m}$, the four $1$-dimensional representations correspond
  to the two rotation idempotents $e_i$ whose index satisfies $i = -i$ in $\mathbb{Z}/2m\mathbb{Z}$,
  namely $i = 0$ and $i = m$. Consequently, the four minimal $1$-dimensional central idempotents
  are $\frac{1}{2}(1 \pm h)e_0$ and $\frac{1}{2}(1 \pm h)e_m$. In contrast,
  $\frac{1}{2}(1 - h)(1 + e_0)$ is not idempotent and $\frac{1}{2}(1 + h)(1 - e_0)$ is not central
  in $\mathbb{C}D_{2m}$ (for instance at $n = 4$, $m = 2$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2402_13986.dihedralEvenDecomp_item_c_not_idempotent`
    ([`DihedralGroup.lean`](Papers/arxiv_2402_13986/DihedralGroup.lean)): proves that in $\mathbb{C}D_4$, the element
    $p = \frac{1}{2}(1 - h)(1 + e_0)$ satisfies $p^2 \ne p$ (witnessed via the sign character
    $\varepsilon(r_k) = 1, \varepsilon(sr_k) = -1$, where $\varepsilon(p) = 2$).
  - `Papers.arxiv_2402_13986.dihedralEvenDecomp_item_d_not_central`
    ([`DihedralGroup.lean`](Papers/arxiv_2402_13986/DihedralGroup.lean)): proves that in $\mathbb{C}D_4$, the element
    $q = \frac{1}{2}(1 + h)(1 - e_0)$ does not commute with $r_1$, and hence is not central in
    $\mathbb{C}D_4$.
- **Adjusted formulation and downstream compatibility**:
  - `Papers.arxiv_2402_13986.dihedralCentralIdemPlus_isIdempotentElem_half`,
    `Papers.arxiv_2402_13986.dihedralCentralIdemMinus_isIdempotentElem_half`, and
    `Papers.arxiv_2402_13986.dihedralCentralIdem_central_of_eq_neg`
    ([`DihedralGroup.lean`](Papers/arxiv_2402_13986/DihedralGroup.lean)) prove that for every $n \ge 1$ and every
    $i \in \mathbb{Z}/n\mathbb{Z}$ with $i = -i$ (namely $i = 0$ for all $n$, and $i = m$ when
    $n = 2m$), $\frac{1}{2}(1 + h)e_i$ and $\frac{1}{2}(1 - h)e_i$ are central idempotents in
    $\mathbb{C}D_n$.
  - Since $e_m$ and $h e_m$ annihilate $\mathfrak{sl}_2(\mathbb{C})$ whenever $n = 2m \ge 4$
    (`groupAlgebraRep_dihedralRotIdem_eq_zero`, `groupAlgebraRep_dihedralRefl_mul_rotIdem_eq_zero`),
    all downstream Section 3 results (`dihedralWeakBasis_subset_weakGTIdeal`,
    `span_quotient_dihedralNormalBasis_eq_top`,
    `finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal`, `weakGTIdeal_eq_span_dihedral`) hold
    without modification.

## Source & Attribution

- **Title**: *WEAK $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$*
- **Author(s)**: Ramon Códamo, Plamen Koshlukov
- **Copyright**: Copyright © 2025 Ramon Códamo, Plamen Koshlukov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13986 (`arXiv:2402.13986`); DOI: https://doi.org/10.1007/s10468-024-10309-2; Algebras and Representation Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2402.13986v1`
(`main.tex`), classifying finite bases of weak $G$-polynomial
identities for the associative-Lie pair $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ across
all finite subgroups of $\mathrm{PGL}_2(\mathbb{C})$ ($\mathbb{Z}_n$, $D_n$, $A_4$, $S_4$, and
$A_5$).

- **Axioms**: Every theorem in `Papers.arxiv_2402_13986` is proved strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.
- **Discrepancies repaired**: Two minor statement discrepancies in `main.tex` (the "some $\chi$"
  wording in Theorem 2 at line 104, and the third and fourth degree-$1$ central
  idempotents of $\mathbb{C}D_{2m}$ at lines 264–265) are witnessed by formalized counterexamples
  and amended; see `## Formalization Notes`. All downstream weak-identity basis theorems
  hold without alteration.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2402_13986`
  and build on canonical carriers from Mathlib, TauCeti, and `PaperLib`
  (`Matrix (Fin 2) (Fin 2) ℂ`, `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`, `PGL(2, ℂ)`,
  `FreeAlgebra ℂ (ℕ × G)`, `Algebra.weakGTIdeal`, `FreeAlgebra.weakGTIdealSpan`,
  `GradedAlgebra.weakGradedTIdeal`, `FreeAlgebra.weakGradedTIdealSpan`, `Algebra.charGrading`,
  `GradedAlgebra.charAction`, `FreeAlgebra.freeGAlgEquivGraded`, `DihedralGroup n`,
  `alternatingGroup`, `Equiv.Perm (Fin 4)`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2402.13986.lean`](Papers/arxiv_2402_13986/) | Root export importing all eleven paper modules. |
| [`PGL2Actions.lean`](Papers/arxiv_2402_13986/PGL2Actions.lean) | $\mathrm{PGL}_2(\mathbb{C})$ conjugation, Skolem–Noether isomorphism $\mathrm{PGL}_2(\mathbb{C}) \simeq \mathrm{Aut}_{\mathbb{C}}(M_2(\mathbb{C}))$, faithful action on $\mathfrak{sl}_2(\mathbb{C})$, standard basis $(e_{11}-e_{22}, e_{12}, e_{21})$, cyclic and dihedral conjugacy normal forms. |
| [`Z2Graded.lean`](Papers/arxiv_2402_13986/Z2Graded.lean) | Natural $\mathbb{Z}_2$-grading of $M_2(D)$ over an infinite integral domain `D` and basis of weak $\mathbb{Z}_2$-graded identities for $(M_2(D), \mathfrak{sl}_2(D))$ (Proposition 6) on `GradedAlgebra.weakGradedTIdeal`. |
| [`Preliminaries.lean`](Papers/arxiv_2402_13986/Preliminaries.lean) | Faithful quotient reduction, generic traceless matrices & relatively free pair $(R^G, S^G)$, conjugation invariance (Lemma 1), Berele's $\mathbb{Z}_2$-action example, sharp action–grading duality (Theorem 2, Lemma 3, Proposition 4, Proposition 5), counterexamples for Theorem 2, and Proposition 6 over $\mathbb{C}$. |
| [`CyclicSpan.lean`](Papers/arxiv_2402_13986/CyclicSpan.lean) | Basis of weak $\mathbb{Z}_2$-identities (`sl2WeakGTIdeal_z2_eq_span`) derived via Proposition 5, Berele's $\mathbb{Z}_2$-action example, and Proposition 6, plus soundness of the five weak $\mathbb{Z}_n$-identity families for $n \ge 3$ (Lemma 8). |
| [`CyclicGroup.lean`](Papers/arxiv_2402_13986/CyclicGroup.lean) | Quotient spanning by cyclic normal-form monomials (Lemma 9), generic-matrix linear independence (Lemma 10), and the cyclic basis theorem for $n \ge 3$ (Theorem 11). |
| [`DihedralBasis.lean`](Papers/arxiv_2402_13986/DihedralBasis.lean) | Dihedral group-algebra operators $e_i, h e_i$, soundness of the ten weak $D_n$-identity families (Lemma 12), normal-form monomials $(\mathcal{B}_1)$–$(\mathcal{B}_5)$, and substituted congruences. |
| [`DihedralSpan.lean`](Papers/arxiv_2402_13986/DihedralSpan.lean) | Quotient spanning by dihedral normal-form monomials (Lemma 13). |
| [`DihedralGroup.lean`](Papers/arxiv_2402_13986/DihedralGroup.lean) | Even-dihedral $\mathbb{C}D_{2m}$ central idempotents (repairs + counterexamples), generic-matrix linear independence (Lemma 14), and the dihedral basis theorem for $n \ge 3$ (Theorem 15). |
| [`PolyhedralActions.lean`](Papers/arxiv_2402_13986/PolyhedralActions.lean) | Irreducibility of $\mathfrak{sl}_2(\mathbb{C})$ under finite subgroups with no abelian subgroup of index $\le 2$ (Lemma 16, and $A_4, S_4, A_5$), Burnside–Jacobson surjectivity $\mathbb{C}G \twoheadrightarrow M_3(\mathbb{C})$, Wedderburn matrix units $\varepsilon_{ij}$, and explicit faithful embeddings $A_4, S_4, A_5 \hookrightarrow \mathrm{PGL}_2(\mathbb{C})$. |
| [`PolyhedralBasis.lean`](Papers/arxiv_2402_13986/PolyhedralBasis.lean) | Matrix-unit weak $G$-identity basis (Lemma 17), normal-form monomials $(\mathcal{B}_1)$–$(\mathcal{B}_4)$, and quotient spanning (Lemma 18). |
| [`PolyhedralGroup.lean`](Papers/arxiv_2402_13986/PolyhedralGroup.lean) | Linear independence of polyhedral normal forms (Lemma 19), explicit normal-form reconstruction examples, and the main polyhedral basis theorem (Theorem 20). |

---

## Source Correspondence

| Source item (`main.tex`, `arXiv:2402.13986v1`) | Lean 4 declaration(s) in `Papers.arxiv_2402_13986` |
|:--- |:--- |
| Introduction (faithful quotient reduction, lines 74–75) | `quotientActionHom`, `quotientEpimorphism`, `mem_weakGTIdeal_sl2_iff_map_quotient`, `mem_gTIdeal_sl2_iff_map_quotient` |
| Section 1 (`(R^G, S^G)`, generic matrices) | `genericSl2Mat`, `pglGenericConjHom`, `genericSl2Aut`, `relFreeAssocSubalg`, `relFreeLieSubalg`, `liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal` |
| Lemma 1 (lines 85–87) | `weakGTIdeal_pglConjHom_eq_of_conj`, `weakGTIdeal_pglConjHom_eq_of_isUnit_conj` |
| Example (Berele's $\mathbb{Z}_2$-action, lines 96–99) | `bereleDiagMatrix`, `z2BereleAction`, `z2SignCharComplex`, `charGrading_z2BereleAction_zero`, `charGrading_z2BereleAction_sign` |
| Theorem 2 (lines 103–105, sharp + counterexamples) | `isHomogeneous_submodule_iff_invariant_complex`, `isHomogeneous_submodule_charGrading_iff_invariant_complex`, `isHomogeneous_elem_iff_common_eigenvector_complex`, `isHomogeneousElem_charGrading_iff_common_eigenvector_complex`, `dualidade1_some_chi_counterexample`, `dualidade1_charGrading_some_g_counterexample` |
| Lemma 3 (lines 107–113) | `isGEquivariant_iff_isGradedHom_complex` |
| Proposition 4 (lines 116–118) | `freeGAlgebra_existsUnique_gradedAlgHom`, `gTIdeal_eq_comap_gradedTIdeal_complex` |
| Proposition 5 (lines 122–124) | `freeGAlgebra_freePair_isHomogeneous`, `isHomogeneous_lieSubalgebra_charGrading_iff_complex`, `freeGPair_existsUnique_gradedPairHom`, `weakGTIdeal_eq_comap_weakGradedTIdeal_complex` |
| Proposition 6 (lines 128–135) | `sl2WeakZ2GradedIdeal_eq_span`, `sl2WeakZ2GradedIdeal_eq_span_complex` |
| Proposition 7 (Section 2, $G = \mathbb{Z}_2$, lines 150–157) | `z2CyclicBasis`, `sl2WeakGTIdeal_z2_eq_span` |
| Lemma 8 (Section 2, lines 179–190) | `cyclicBasis`, `cyclicBasis_subset_weakGTIdeal` |
| Lemma 9 (Section 2, lines 198–211) | `cyclicNormalMonomials`, `span_quotient_cyclicNormalMonomials_eq_top` |
| Lemma 10 (Section 2, lines 214–242) | `finsupp_cyclicNormalMonomials_eq_zero` |
| Theorem 11 (Section 2, $G = \mathbb{Z}_n$, $n \ge 3$, lines 245–250) | `sl2WeakGTIdeal_cyclicPGLAction_eq_span`, `exists_sl2WeakGTIdeal_cyclic_eq_span` |
| Section 3, even $\mathbb{C}D_{2m}$ central idempotents (lines 262–265, repairs + counterexamples) | `dihedralCentralIdemPlus_isIdempotentElem_half`, `dihedralCentralIdemMinus_isIdempotentElem_half`, `dihedralCentralIdem_central_of_eq_neg`, `dihedralEvenDecomp_item_c_not_idempotent`, `dihedralEvenDecomp_item_d_not_central` |
| Lemma 12 (Section 3, lines 282–299) | `dihedralWeakBasis`, `dihedralWeakBasis_subset_weakGTIdeal` |
| Lemma 13 (Section 3, lines 318–355) | `dihedralNormalBasis`, `span_quotient_dihedralNormalBasis_eq_top` |
| Lemma 14 (Section 3, lines 359–469) | `finsupp_dihedralNormalBasis_eq_zero_of_mem_weakGTIdeal` |
| Theorem 15 (Section 3, $G = D_n$, $n \ge 3$, lines 472–477) | `weakGTIdeal_dihedralPGLAction_eq_span`, `weakGTIdeal_eq_span_dihedral` |
| Lemma 16 (Section 4, irreducibility, lines 482–484) | `sl2_isSimpleModule_of_no_abelian_index_le_two`, `sl2_isSimpleModule_of_faithful_polyhedral`, `exists_faithful_pgl2_polyhedral` |
| Lemma 17 (Section 4, lines 496–513) | `polyhedralBasis`, `polyhedralBasis_subset_weakGTIdeal` |
| Lemma 18 (Section 4, lines 522–542) | `polyhedralNormalSet`, `exists_sub_finsupp_polyhedralNormalWord_mem` |
| Lemma 19 (Section 4, lines 553–570) | `finsupp_polyhedralNormalWord_eq_zero_of_mem` |
| Section 4, Examples (lines 574–597) | `polyhedralNormalWord_reconstruct_example_one`, `polyhedralNormalWord_reconstruct_example_two` |
| Theorem 20 (Section 4, $G \in \{A_4, A_5, S_4\}$, lines 600–602) | `weakGTIdeal_eq_polyhedralBasis_of_isSimpleModule`, `weakGTIdeal_eq_polyhedralBasis_of_faithful_polyhedral` |
