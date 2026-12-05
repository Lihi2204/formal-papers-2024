# Invertibility in the Misère Multiverse (`arXiv:2410.06924`)

Lean 4 formalization of Alfie Davies and Vishal Yadav, *"Invertibility in the Misère Multiverse"* (`arXiv:2410.06924`, *The Electronic Journal of Combinatorics*, DOI `10.37236/13504`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Source inspected: `paper.tex` (`arXiv:2410.06924`, DOI `10.37236/13504`).

### 1. Missing conjugate-closure or Right-strength hypothesis in `prop:birth1`

- **Source location**: Section 4, Proposition `prop:birth1` (`paper.tex`, lines 1043–1053).
- **Note**: The compiled statement reads: *"If $\mathcal{A}$ is a hereditary set of games and $G\in\mathcal{M}_{\mathrm{aug}}$ has formal birthday 1, then: $G+\overline{G}\equiv_{\mathcal{A}} 0$ if and only if $G+\overline{G}$ is Left $\mathcal{A}$-strong."* Applying `prop:maint+strong-implies` to both $G+\overline{G}\ge_{\mathcal{A}} 0$ and $0\ge_{\mathcal{A}} G+\overline{G}$ requires both Left $\mathcal{A}$-strength and Right $\mathcal{A}$-strength of $G+\overline{G}$. When $\mathcal{A}$ is closed under conjugation (for example, any misère universe), self-conjugacy of $G+\overline{G}$ makes Right $\mathcal{A}$-strength equivalent to Left $\mathcal{A}$-strength; for a general hereditary set or monoid of plain games that is not conjugate-closed, Left $\mathcal{A}$-strength alone does not imply $G+\overline{G}\equiv_{\mathcal{A}} 0$.
- **Lean counterexample**: `Papers.arxiv_2410_06924.errata_prop_birth1_counterexample` (and `errata_prop_birth1_twoElem_counterexample`) in `Papers/arxiv-2410.06924/Errata.lean`. Taking the plain hereditary game monoid $\mathcal{A} = \{0, 1, 2, \dots\}$ (`errataNatMonoid := Set.range natGame`, or its two-element hereditary subset $\{0, 1\}$) and the plain birthday-1 game $G = * = \{0 \mid 0\}$, the unique Left end in $\mathcal{A}$ is $0$ and $* + \overline{*}$ is a Left first-player win, so $* + \overline{*}$ is Left $\mathcal{A}$-strong. Testing against $1 = \{0 \mid \cdot\} \in \mathcal{A}$, Right wins $0 + 1 = 1$ moving first whereas Right loses $* + \overline{*} + 1$ moving first (Right's unique move leads to $* + 1$, where Left moves to $*$ and wins), so $* + \overline{*} \not\equiv_{\mathcal{A}} 0$.
- **Formalized statement**: `Papers.arxiv_2410_06924.prop_birth1` in `Papers/arxiv-2410.06924/Reduced.lean` proves both that $G + \overline{G} \equiv_{\mathcal{A}} 0 \iff \text{IsLeftStrong }\mathcal{A}\;(G + \overline{G}) \land \text{IsRightStrong }\mathcal{A}\;(G + \overline{G})$ for every hereditary set $\mathcal{A}$, and that $G + \overline{G} \equiv_{\mathcal{A}} 0 \iff \text{IsLeftStrong }\mathcal{A}\;(G + \overline{G})$ whenever $\mathcal{A}$ is additionally conjugate-closed (which covers every universe application in the paper, including `cor:birth-1-invert` and `thm:reduced`).

### 2. Typographical sign in row 3 of the Section 4.4 comparison table

- **Source location**: Section 4.4 ("Super starkillers"), comparison table (`paper.tex`, line 1223).
- **Note**: Row 3 of the table lists $\{\cdot \mid \{* \mid \overline{1}\}\}$ as an example that is simultaneously a disintegrator, a starkiller, and a super starkiller. However, the unique Right option $y = \{* \mid \overline{1}\}$ has unique Right option $\overline{1} = \{\cdot \mid 0\}$, which is a Left end ($\outcome^L(\overline{1}) = \mathscr{L}$). Hence $\outcome^R(y) = \mathscr{L} \neq \mathscr{R}$, so $\{\cdot \mid \{* \mid \overline{1}\}\}$ is a disintegrator but neither a starkiller nor a super starkiller.
- **Lean witness**: `Papers.arxiv_2410_06924.tableGameThreeUnamended_classification` in `Papers/arxiv-2410.06924/Reduced.lean` verifies `IsDisintegrator tableGameThreeUnamended ∧ ¬ IsStarkiller tableGameThreeUnamended ∧ ¬ IsSuperStarkiller tableGameThreeUnamended`.
- **Amended example**: Replacing $\overline{1}$ by $1 = \{0 \mid \cdot\}$ yields `tableGameThree` $= \{\cdot \mid \{* \mid 1\}\}$, for which `Papers.arxiv_2410_06924.comparison_table_witnesses` in `Papers/arxiv-2410.06924/Reduced.lean` proves all three rows of the table (`IsDisintegrator ∧ ¬ IsStarkiller ∧ ¬ IsSuperStarkiller`, `¬ IsDisintegrator ∧ IsStarkiller ∧ ¬ IsSuperStarkiller`, and `IsDisintegrator ∧ IsStarkiller ∧ IsSuperStarkiller`).

### 3. Set-level vs. monoid-level quantification in Definition 5.7 (weakening ends)

- **Source location**: Section 5, Definition 5.7 (`paper.tex`, lines 1431–1441; compare lines 1454–1463).
- **Note**: Definition 5.7 defines a Left end $X \in \mathcal{M}$ to be *Left weakening* if *"every set of games containing $X$ is Left weak."* Under universal quantification over arbitrary sets $\mathcal{A}$ (not closed under addition), no plain game $X$ satisfies this condition: for any plain $X \in \mathcal{M}$ of formal birthday $b = \tilde{b}(X)$, taking the singleton set $\mathcal{A} = \{X\}$ and the non-Left-end-like plain game $G = \{\overline{b + 1} \mid \cdot\}$, Left moves on $G + X$ to $\overline{b + 1} + X$ and wins (since $\overline{b + 1}$ gives Left no moves and forces Right to play at least $b + 1 > \tilde{b}(X)$ moves), so $G$ is Left $\{X\}$-strong and $\{X\}$ is not Left weak. Immediately afterwards (lines 1454–1463, `thm:weakening-game`), the paper works with monoids of games (`IsGameMonoid`) and universes, where $\{\cdot \mid 2\}$ is indeed a weakening Left end.
- **Lean counterexample**: `Papers.arxiv_2410_06924.not_isLeftWeakening`, `Papers.arxiv_2410_06924.not_isRightWeakening`, and `Papers.arxiv_2410_06924.not_isWeakening` in `Papers/arxiv-2410.06924/Errata.lean` prove `∀ X : AugGame, ¬ IsLeftWeakening X`, `¬ IsRightWeakening X`, and `¬ IsWeakening X`.
- **Formalized statement**: `Papers.arxiv_2410_06924.IsMonoidLeftWeakening`, `IsMonoidRightWeakening`, `IsUniverseWeakeningLeftEnd`, `isMonoidRightWeakening_conj_iff`, `exists_isMonoidLeftWeakening_iff_of_conjClosed`, and `isMonoidLeftWeakening_leftEndTwo` in `Papers/arxiv-2410.06924/Weak.lean` formalize the inhabited monoid- and universe-level weakening predicates used in `thm:weakening-game` and `cor:universe-weak`.

### 4. Zero-membership hypothesis in `prop:conj-subgroup` and `cor:left-end-invert`

- **Source location**: Section 3, Proposition `prop:conj-subgroup` (`paper.tex`, lines 550–567) and Section 5, Corollary `cor:left-end-invert` (`paper.tex`, lines 1495–1501).
- **Note**: In `paper.tex`, a monoid of games $\mathcal{A}$ is only required to have an additive identity modulo $\mathcal{A}$ (not necessarily $0 \in \mathcal{A}$ as a game form; for example, $\mathcal{J} = \langle \overline{1}, \{\cdot \mid 2\} \rangle$ has identity $\overline{1} + \{\cdot \mid 2\} \equiv_{\mathcal{J}} 0$ while $0 \notin \mathcal{J}$). When $0 \notin \mathcal{A}$, the set $\mathcal{A}^{\overline{\times}}$ can be empty—in particular, `conjInvSet monoidJ = ∅` when `0 ∉ monoidJ`—so its image in $(\mathcal{A}/{\equiv_{\mathcal{A}}})^\times$ does not contain the monoid identity and cannot form a subgroup (or the trivial group $\{1\}$).
- **Formalized statements**: `Papers.arxiv_2410_06924.prop_conj_subgroup` (`Papers/arxiv_2410_06924/Basic.lean`) proves `conjInvSet A ⊆ invSet A` and closure under `conj` and `+` for every `IsGameMonoid A`, while `conjInvSubgroup hA h0 ≤ (MonoidQuot A)ˣ` explicitly assumes `h0 : (0 : AugGame) ∈ A`. Likewise, `cor_left_end_invert` (`Papers/arxiv_2410_06924/Weak.lean`) proves `(∀ G ∈ invSet A, G.IsLeftEnd) ∧ (∀ G ∈ conjInvSet A, G = 0)` for any `IsGameMonoid A` containing `leftEndTwo`, while `mem_conjInvSubgroup_iff_eq_one_of_leftEndTwo_mem` explicitly assumes `h0 : (0 : AugGame) ∈ A` for `conjInvSubgroup hA h0 = {1}`.

## Source & Attribution

- **Title**: *Invertibility in the Misère Multiverse*
- **Author(s)**: Alfie Davies, Vishal Yadav
- **Year**: 2024 (arXiv preprint `arXiv:2410.06924`); 2025 (journal publication, *The Electronic Journal of Combinatorics*, DOI `10.37236/13504`)
- **Copyright**: Copyright © 2024–2025 Alfie Davies, Vishal Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06924 (`arXiv:2410.06924`); DOI: https://doi.org/10.37236/13504; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and Appendix A play lemmas in `paper.tex` (Sections 2–5 and Appendix A) are formalized, together with canonical `Prop` formulations of the paper's yes/no open problems (`RankOneInvertibleQuestion`, `BoundedBirthdayInvertibleQuestion`, `ReducedImpliesWeakQuestion`, `WeakHasWeakeningEndQuestion`, `MonoidWeakHasWeakeningEndQuestion`). Open-ended research prompts (`prob:inverses`, `prob:characterise-weakening`, and Section 6) are non-boolean and therefore not encoded as `Prop` predicates.
- **Source discrepancies**: Four minor source discrepancies are documented in `## Formalization Notes` with compiling counterexamples and amended statements (`prop:birth1` for non-conjugate-closed hereditary sets, row 3 of the Section 4.4 comparison table, set-level vs. monoid-level quantification in Definition 5.7, and the `0 ∈ A` hypothesis for the subgroup assertions in `prop:conj-subgroup` and `cor:left-end-invert`).

## Shared Mathematical Library (`PaperLib.SetTheory.Game`)

The paper's theorems are stated directly on the reusable augmented misère game carriers in `PaperLib.SetTheory.Game`:

- `PaperLib.SetTheory.Game.MisereForm`: augmented combinatorial game forms (`SetTheory.AugGame`) with finite option sets and Left/Right tombstones, formal birthday, disjunctive sum (`AddCommMonoid`), conjugation, outcomes (`SetTheory.MisereOutcome`), and structural translations between plain forms and short `SetTheory.PGame`s (`AugGame.toPGame`, `PGame.toAugGame`).
- `PaperLib.SetTheory.Game.MisereUniverse`: hereditary, additive, conjugate-closed, and dicotic-closed sets; misère universes (`SetTheory.MisereUniverse`) including $\mathcal{M}$, $\mathcal{D}$, and $\mathcal{E}$; modulo-$\mathcal{A}$ preorder/equivalence, maintenance, strength, and Siegel's Comparison Theorem (`AugGame.misereLE_iff`).
- `PaperLib.SetTheory.Game.MisereExpansion`: reversibility, domination, unnecessary tombstones, and the $\mathcal{U}$-expansion $\hat{\mathcal{U}}$ (`AugGame.HasExpansion`) with pomonoid monotonicity and congruence.
- `PaperLib.SetTheory.Game.MisereSimplest`: existence and uniqueness of $\mathcal{U}$-simplest forms (`AugGame.IsSimplestForm`, `AugGame.simplestForm`).

## Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2410_06924` and are re-exported by `Papers/arxiv-2410.06924.lean`:

| Paper Section | Module | Main Declarations |
| --- | --- | --- |
| §2 Preliminaries (`thm:pomonoid`, `def:invertible`, `def:conj-invertible`, `prop:0-invertible`, `prop:conj-subgroup`) | `Papers/arxiv-2410.06924/Basic.lean` | `HatQuot`, `thm_pomonoid`, `IsGameMonoid`, `IsMisereInvertible`, `IsConjInvertible`, `HasConjugateProperty`, `prop_zero_conjInvertible`, `conjInvSubgroup`, `prop_conj_subgroup`, `IsSubposition`, `IsReducedSet`, `IsReducedUniverse` |
| §2–§3 (`prop:comp-implies`, `prop:maint+strong-implies`, `lem:tech`, `thm:conjugate-property`, $\mathcal{S} \cong \mathbb{Z}$, `thm:invertibility-characterisation`, $\mathcal{D}^\times$) | `Papers/arxiv-2410.06924/Invertibility.lean` | `prop_comp_implies`, `prop_maint_strong_implies`, `lem_tech`, `lem_tech_right`, `isConjInvertible_hat_of_invertible`, `thm_conjugate_property`, `intMonoid`, `monoidQuotIntMonoidEquiv`, `thm_invertibility_characterisation`, `thm_dicot_invertible` |
| §3 Dead-ending characterization ($\mathcal{E}^\times$) | `Papers/arxiv-2410.06924/DeadEnding.lean` | `thm_deadEnding_invertible` |
| §4 & Appendix A (day-1 forms, repaired `prop:birth1`, disintegrators, starkillers, super starkillers, table, non-closure, remaining forms, `prob:rank1`) | `Papers/arxiv-2410.06924/Reduced.lean` | `dayOneForms`, `simplestForm_formalBirthday_one_cases`, `prop_birth1`, `IsDisintegrator`, `lem_disintegrator`, `lem_not_disintegrator`, `IsStarkiller`, `lem_starkiller`, `lem_not_starkiller`, `IsSuperStarkiller`, `lem_super_starkiller`, `lem_not_super_starkiller`, `comparison_table_witnesses`, `dreamCounterexample_nonclosure`, `misereEquiv_tombZeroLeft_add_conj_zero`, `misereEquiv_tombStarBoth_add_self_zero`, `RankOneInvertibleQuestion` |
| §4 Main theorems (`cor:invertible-birthdays`, `cor:birth-1-invert`, `prop:disintegrator`, `prop:starkiller`, dead-ending `*` corollary, birthday-1 existence theorem, `prop:super-starkiller`, `thm:reduced`) | `Papers/arxiv-2410.06924/ReducedMain.lean` | `cor_birth_one_invert`, `cor_invertible_birthdays`, `prop_disintegrator`, `prop_starkiller`, `cor_deadEnding_star_invertible`, `thm_birth_one_invertible_exists`, `prop_super_starkiller`, `thm_reduced` |
| §5 Weak universes (`def:weak`, `prop:weak-agree`, `prop:weak-implies-red`, `cor:weak-implies-red`, `thm:weakening-game`, `cor:universe-weak`, $\mathcal{D}(\{\cdot \mid 2\})$, uncountable family, `cor:left-end-invert`, $\mathcal{J} \cong \mathbb{Z}$) | `Papers/arxiv-2410.06924/Weak.lean` | `IsLeftWeak`, `IsRightWeak`, `IsWeak`, `prop_full_isWeak`, `prop_weak_agree`, `prop_weak_implies_reduced`, `cor_weak_implies_reduced`, `thm_weakening_game`, `cor_universe_weak`, `cor_left_end_invert`, `minWeakUniverse`, `minWeakUniverse_minimal_reduced`, `not_countable_weak_universes`, `not_countable_reduced_universes`, `monoidJ`, `monoidQuotJMulEquivInt`, `ReducedImpliesWeakQuestion`, `WeakHasWeakeningEndQuestion` |
| §4–§5 formalization notes witnesses (`prop:birth1`, Definition 5.7) | `Papers/arxiv-2410.06924/Errata.lean` | `errataNatMonoid`, `errata_prop_birth1_counterexample`, `errata_prop_birth1_twoElem_counterexample`, `not_isLeftWeakening`, `not_isRightWeakening`, `not_isWeakening` |
