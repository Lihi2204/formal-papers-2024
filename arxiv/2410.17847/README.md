# Formalization of `arXiv:2410.17847v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dagur Asgeirsson, *"A formal characterization of discrete condensed
objects"* (`arXiv:2410.17847v3`), developed entirely inside `namespace Papers.arxiv_2410_17847`
on canonical `Mathlib` condensed-mathematics carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All file and line references below refer to the compiled LaTeX source of Dagur Asgeirsson, *"A
formal characterization of discrete condensed objects"*, `arXiv:2410.17847v3` (`main.tex` and
included files).

### 1. Section 3, Proposition 3.6 (`prop:isDiscrete_iff_forget`, `3-constant.tex:56-65`)

- **Compiled source statement (`3-constant.tex:56-58`)**: Let $\mathcal{C}$ be a category equipped
  with a Grothendieck topology $J$, let $\mathcal{A}$ and $\mathcal{B}$ be categories with weak
  sheafification with respect to $J$, and let $U : \mathcal{A} \to \mathcal{B}$ be a functor that
  preserves sheafification and has sheaf composition with respect to $J$. Suppose that the
  constant sheaf functors $\mathcal{A} \to \mathsf{Sh}_J(\mathcal{C}, \mathcal{A})$ and
  $\mathcal{B} \to \mathsf{Sh}_J(\mathcal{C}, \mathcal{B})$ are both fully faithful, and that
  $\mathcal{C}$ has a terminal object $*$. Then an $\mathcal{A}$-valued sheaf $F$ on
  $\mathcal{C}$ is constant if and only if $U \circ F$ is constant.
- **Note**: The statement in `3-constant.tex:56-58` omits the hypothesis that the functor
  $U : \mathcal{A} \to \mathcal{B}$ reflects isomorphisms. In the proof (`3-constant.tex:64`),
  the text invokes Proposition 2.9 (`prop:reflectsIso_etc`, `2c-sheafification.tex:17-24`),
  item (3) of which explicitly assumes that $U$ reflects isomorphisms in order to conclude that
  the sheaf composition functor $F_U$ reflects isomorphisms.
- **Compiling genuine-carrier counterexample**: Without the hypothesis that $U$ reflects
  isomorphisms, the backward implication ($U \circ F$ constant $\implies F$ constant) fails even
  when all stated hypotheses hold. In `Papers/arxiv-2410.17847/ConstantSheaves.lean`,
  `Papers.arxiv_2410_17847.not_isConstant_of_sheafCompose_without_reflectsIsomorphisms`
  instantiates the statement on the site $(\mathsf{Fin}\ 2, \bot)$ (with terminal object $1$,
  where every presheaf is a sheaf), $\mathcal{A} = \mathcal{B} = \mathsf{Type}$, and the
  constant functor $U : \mathsf{Type} \to \mathsf{Type}$ sending every type to $\mathsf{PUnit}$:
  all stated hypotheses of Proposition 3.6 hold, the postcomposed sheaf $U \circ F$ for the
  presheaf $F$ with $F(0) = \mathsf{Bool}$ and $F(1) = \mathsf{PUnit}$ (`counterexampleSheaf`)
  is constant, yet $F$ is not constant because $\mathsf{Bool} \not\cong \mathsf{PUnit}$.
- **Formalization**: In `Papers/arxiv-2410.17847/ConstantSheaves.lean`,
  `Papers.arxiv_2410_17847.isConstant_iff_sheafCompose_of_reflectsIsomorphisms` adds the
  typeclass hypothesis `[U.ReflectsIsomorphisms]` (matching Proposition 2.9(3) and the linked
  `Mathlib` declaration `CategoryTheory.Sheaf.isConstant_iff_forget`) and proves the equivalence
  following the paper's proof.

## Source & Attribution

- **Title**: *A formal characterization of discrete condensed objects*
- **Author(s)**: Dagur Asgeirsson
- **Copyright**: Copyright © 2024 Dagur Asgeirsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17847 (`arXiv:2410.17847v3`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled mathematical coverage**: All compiled definitions, constructions, lemmas,
  propositions, theorems, and corollaries in `main.tex` (`1-intro.tex` through `8-summary.tex`,
  stopping at `\end{document}`) are formalized with full proofs following the paper's arguments
  (rather than reducing to single-line library wrappers), for both condensed objects (`CompHaus` /
  `Profinite`) and light condensed objects (`LightProfinite`).
- **Expository application subsection**: Section 1.2 (`subsec:application`, `1-intro.tex:94-121`)
  is an expository overview of solid abelian groups (explicitly noted by the author as not
  formalized in the paper and containing no numbered definitions or theorem environments).
- **Note**: Section 3, Proposition 3.6 (`prop:isDiscrete_iff_forget`,
  `3-constant.tex:56-65`) omits the hypothesis `[U.ReflectsIsomorphisms]` in its statement while
  invoking it in its proof; see `## Formalization Notes` for the compiling counterexample and
  amended statement.

## Module Structure

| Module | Source sections | Main contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2410.17847.lean`](Papers/arxiv_2410_17847/) | Umbrella | Re-exports all five formalization modules |
| [`Sheafification.lean`](Papers/arxiv_2410_17847/Sheafification.lean) | §2.1, §2.3 (`2a-generalities-adj.tex`, `2c-sheafification.tex`) | Adjunction criteria via monad transport, initial/final functors, sheafification, `sheafCompose`, `PreservesSheafification`, concrete sites |
| [`LocallyConstant.lean`](Papers/arxiv_2410_17847/LocallyConstant.lean) | §2.2, §4 (`2b-size.tex`, `4-functors.tex`) | `CompHausLike.{u} P` locally constant adjunction `L ⊣ U`, fiberwise presheaf extensionality, naturality, triangle identities, `L ≅ D`, full faithfulness, Theorem A |
| [`ConstantSheaves.lean`](Papers/arxiv_2410_17847/ConstantSheaves.lean) | §3 (`3-constant.tex`) | Constant sheaf adjunction, essential-image & counit criteria, commutation triangle with `sheafCompose`, reflection under `ReflectsIsomorphisms`, Proposition 3.6 counterexample |
| [`ProfiniteColimit.lean`](Papers/arxiv_2410_17847/ProfiniteColimit.lean) | §5 (`5-colimit.tex`) | Discrete quotients, cofiltered/sequential limits, colimit condition & `colimit.desc`, comma-category `Extend` initiality/finality, 3-step left Kan extension isomorphism chain |
| [`DiscreteCharacterization.lean`](Papers/arxiv_2410_17847/DiscreteCharacterization.lean) | §1, §5 (`thm:main_colimit`), §6, §7 (`1-intro.tex`, `6-modules.tex`, `8-summary.tex`) | Definition 1.1, Theorems A, B, and C, condensed `R`-module constant-sheaf isomorphism and full faithfulness, 5-condition summary equivalences (`thm:summary`, `thm:summary_mod`, Remark 7.3), non-vacuity checks |
