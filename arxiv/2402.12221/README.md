# Formalization of `arXiv:2402.12221` (Mark L. Lewis)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `main.tex` (`arXiv:2402.12221`, Mark L. Lewis, *"A lower bound on the size of maximal abelian subgroups"*).

### 1. Nonabelian-or-Trivial Hypothesis in Theorem 3.7 (Section 3, lines 389–403)

- **Compiled statement**: Theorem 3.7 states for an arbitrary group $G$ and subgroup $A \le G$ that the following are equivalent:
  1. $A$ is maximal abelian;
  2. $A = \prod_{a \in A \setminus Z(G)} Z(a) = \bigcap_{a \in A \setminus Z(G)} C_G(a)$;
  3. there exists a subset $a_1, \dots, a_n \in A \setminus Z(G)$ such that $A = \prod_{i=1}^n Z(a_i) = \bigcap_{i=1}^n C_G(a_i)$.
- **Note**: Even under the paper's Section 1 standing finiteness assumption (`[Finite G]`, line 84), implication `(1) → (2)` and `(1) → (3)` fail for every nontrivial finite abelian group $G$. Indeed, when $G$ is abelian, the unique maximal abelian subgroup is $A = G = Z(G)$, so $A \setminus Z(G) = \emptyset$. The empty product in (2) is $\{1\} \ne G$ while the empty intersection is $G$ (breaking the equality in (2)), and in (3) taking $n = 0$ gives $\{1\} \ne G$ while no $a_i \in A \setminus Z(G)$ exist for $n \ge 1$. Note that (2) and (3) remain unconditionally equivalent to each other and still imply (1) for all finite groups, and all three conditions hold when $G$ is trivial (`Subsingleton G`).
- **Lean 4 counterexample**: `Papers.arxiv_2402_12221.counterexample_threeg5_abelian` in [`MaximalAbelian.lean`](Papers/arxiv_2402_12221/MaximalAbelian.lean) exhibits the finite $2$-group $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ with $A = \top$, proving (1) holds while both (2) and (3) fail.
- **Formalization**: `Papers.arxiv_2402_12221.maximal_abelian_tfae` in [`MaximalAbelian.lean`](Papers/arxiv_2402_12221/MaximalAbelian.lean) adds the hypothesis `(hnc : ¬ IsMulCommutative G ∨ Subsingleton G)` alongside `[Finite G]` (and `biSup_eq_biInf_iff_exists_orderedSetProd_eq_iInf` / `maximal_abelian_of_biSup_eq_biInf` establish the unconditional `(2) ↔ (3)` and `(2) → (1)` parts without `hnc`).

## Source & Attribution

- **Title**: *A lower bound on the size of maximal abelian subgroups*
- **Author(s)**: Mark L. Lewis
- **Copyright**: Copyright © 2024 Mark L. Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12221 (`arXiv:2402.12221v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and constructions in the compiled source `main.tex` (`arXiv:2402.12221`, lines 1–541 up to `\end{document}`, excluding `%`-commented drafts and post-`\end{document}` notes). Every result—including the structural theory of semi-extraspecial $p$-groups, the Beisiegel–Verardi inequality $m \le n$, and the generalized semifield group sharpness construction—is proved **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero additional axioms.

One minor statement refinement is documented in `## Formalization Notes`: in Section 3 (Theorem 3.7), the equivalence `(1) ↔ (2) ↔ (3)` requires `G` to be either nonabelian or trivial (`¬ IsMulCommutative G ∨ Subsingleton G`) under the paper's standing `[Finite G]` assumption, as witnessed by the compiling counterexample `counterexample_threeg5_abelian` on `Multiplicative (ZMod 2)`. The closing conditional observation of Section 4 (`semiExtraspecial_conditional_bound`) is formalized conditionally on the dichotomy `(1)` posed as an open question in Section 4; the speculative computational remarks on isoclinism counts for order $p^9$ are outside formal theorem scope.

## Module Map

| Module | Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`CentersOfCentralizers.lean`](Papers/arxiv_2402_12221/CentersOfCentralizers.lean) | Sections 1–2 (Lemmas 2.1–2.4) | `centerCentralizer`, `centerCentralizerSet`, `centerCentralizerSetWithin`, `center_eq_iInf_centralizer`, `centerCentralizer_eq_iInf_centralizer`, `mem_centralizer_iff_centerCentralizer_le`, `centerCentralizer_le_iff_comm`, `isMulCommutative_iff_forall_centerCentralizer_le` |
| [`MaximalAbelian.lean`](Papers/arxiv_2402_12221/MaximalAbelian.lean) | Section 3 (Lemmas 3.1–3.6, Theorem 3.7) | `orderedSetProd`, `centerCentralizer_le_of_maximal_abelian`, `center_le_of_maximal_abelian`, `maximal_abelian_centralizer_of_isMulCommutative`, `eq_centralizer_of_quotient_center_eq_zpowers`, `exists_eq_centralizer_of_prime_relIndex`, `iSup_centerCentralizer_le_center_iInf`, `isMulCommutative_iff_le_iInf_of_eq_orderedSetProd`, `maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd`, `maximal_abelian_tfae`, `counterexample_threeg5_abelian` |
| [`LowerBound.lean`](Papers/arxiv_2402_12221/LowerBound.lean) | Sections 1 and 3 (Theorems 1.1–1.2) | `exists_isGreatest_centerCentralizer_and_centralizer_index`, `exists_isGreatest_centerCentralizerSet_and_centralizer_index`, `mul_le_of_local_bound`, `lower_bound_maximal_abelian_local`, `lower_bound_maximal_abelian`, `dihedralGroup_four_witness` |
| [`SemiExtraspecialBound.lean`](Papers/arxiv_2402_12221/SemiExtraspecialBound.lean) | Section 4 (Corollary 4.1, extraspecial remark, Lemma 4.2, closing observation) | `semiExtraspecial_sharp_bound`, `semiExtraspecial_general_bound`, `extraspecial_maximal_abelian_natCard`, `exists_ultraspecial_maximal_abelian_card_pow_add_two`, `semiExtraspecial_conditional_bound`, `ultraspecial_three_three_witness` |

## Reusable Background Theories (`PaperLib/`)

* `PaperLib/GroupTheory/PGroup/SemiExtraspecial.lean`: paper-independent theory of semi-extraspecial and ultraspecial $p$-groups (`Group.IsSemiExtraspecialPGroup`, `Group.IsUltraspecialPGroup`), special structure ($\Phi(G) = [G, G] = Z(G)$), $[G : C_G(a)] = |Z(G)|$, $[Z(C_G(a)) : Z(G)] \le |Z(G)|$, and the Beisiegel–Verardi inequality $|Z(G)|^2 \le [G : Z(G)]$ via Pfaffian polynomials and Chevalley–Warning.
* `PaperLib/GroupTheory/PGroup/SemifieldGroup.lean`: generalized semifield groups `Group.GeneralizedSemifieldGroup α β hβ`, power and commutator laws, ultraspeciality over finite nonassociative division rings (`NonAssocRing.IsDivisionRing`) and `GaloisField p n`, and centralizer formula `Group.GeneralizedSemifieldGroup.centralizer_zero_left`.

## Verification

Verified on `HEAD` with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
