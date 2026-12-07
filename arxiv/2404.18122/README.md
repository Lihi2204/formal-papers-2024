# A Characterisation of Semigroups with Only Countably Many Subdirect Products with $\mathbb{Z}$ (`arXiv:2404.18122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Ashley Clayton, Catherine Reilly, and Nik Ruškuc, *A characterisation of semigroups with only countably many subdirect products with $\mathbb{Z}$* (`arXiv:2404.18122v1`, `main.tex`).

## Formalization Notes

All formalizable theorem, proposition, lemma, corollary, and claim statements in `main.tex` (`arXiv:2404.18122v1`, dated `2024-04-28`) hold verbatim as stated without repair hypotheses. For traceability, we record four minor formalization notes on proof exposition and typographical slips in the source that do not affect any theorem statement:

- `main.tex:242,384`: writes $T = \bigcup_{x \in S} T_x$ as shorthand for $T = \bigcup_{x \in S} (T_x \times \{x\})$.
- `main.tex:496–497`: typographical slips "at east" for "at least" and $y = z_1 a z_2 \in I$ for $y = z_1 x z_2 \in I$.
- `main.tex:622`: in the proof of Claim 6, the text cites Claim 5 for $\phi(2m, x^2) = (2m, x'')$; strictly speaking, Claim 5 yields $\phi(2m, x^2) = (\epsilon \cdot 2m, x'')$ with $\epsilon = \pm 1$, and $\epsilon = 1$ (when $m > 0$) follows because $\phi(m, x) = (a, x') \in (M_2 \setminus \{0\}) \times K$ by Claim 4 forces $a > 0$ (as $M_2 \subseteq \mathbb{N}_0$), while for $m = 0$ both signs agree (`Papers/arxiv_2404_18122/NonRegularDirect.lean`, `mulEquiv_subdirectPM_K_fst`).
- `main.tex:672`: typographical slip $\mathbb{Z} \leq \mathbb{N}_0$ for $Z' \leq -\mathbb{N}_0$.

## Source & Attribution

- **Title**: *A characterisation of semigroups with only countably many subdirect products with $\mathbb{Z}$*
- **Authors**: Ashley Clayton, Catherine Reilly, Nik Ruškuc
- **Copyright**: Copyright © 2024 the authors (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2404.18122](https://arxiv.org/abs/2404.18122) (`arXiv:2404.18122v1`, submitted 2024-04-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint (translating definitions, statements, and proofs into Lean 4 and supplying a self-contained proof of the positive-integer subsemigroup comparison theorem). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- **Umbrella module**: [`Papers/arxiv_2404_18122.lean`](Papers/arxiv_2404_18122/) (`Papers.arxiv_2404_18122`, declarations in `namespace Papers.arxiv_2404_18122`).
- **Scope**: Covers every theorem, proposition, lemma, corollary, and claim in `main.tex` (`thm:main`, Section 2 `(J1)–(J5)`, Section 3 `la:Te`–`co:1imp2`, Section 4 `pro:nonreg` and Claims `cl:JPM`–`cl:phimx`, and Section 5 `co:subs` plus the final $\mathbb{N} \times S$ vs $\mathbb{Z} \times S$ comparison corollary). The three open questions at the end of Section 5 (lines 696–705) are non-assertive research problems and are left unformalized.
- **Reusable `PaperLib` infrastructure**:
  - `PaperLib.GroupTheory.Semigroup.Subdirect`: binary subdirect products `Subsemigroup.IsSubdirectProduct`, countability of finitely generated subsemigroups in countable ambient magmas, isomorphism setoids `Subsemigroup.isoSetoid` and `Subsemigroup.isoSetoidOn`, and injective-homomorphism transfer.
  - `PaperLib.GroupTheory.Semigroup.FiniteStructure`: Green's $\mathcal{J}$-poset `Semigroup.GreenJPoset`, finite-semigroup properties `(J1)–(J5)`, the minimal ideal `Semigroup.kernelIdeal`, and completely regular subsemigroup characterizations.
  - `PaperLib.NumberTheory.NumericalSemigroup.IntSubsemigroup`: classification and finite generation of additive subsemigroups of $\mathbb{N}$ and $\mathbb{Z}$.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`RegularDirect.lean`](Papers/arxiv_2404_18122/RegularDirect.lean) | Section 3 (`sec:Sreg`, `la:Te`–`co:1imp2`, lines 224–395) & union-of-groups helper | `fiber`, `fiberAddSubsemigroup`, `fiber_addSubsemigroup_classification`, `fiber_four_cases_of_isSubdirectProduct`, `isAddFG_fiberAddSubsemigroup`, `fiberPairCase`, `exists_fiber_cases_of_isSemigroupInverse`, `finite_fiber_sdiff_add_fiber`, `exists_finset_fiber_subset_closure`, `isMulFG_of_isSubdirectProduct_of_isRegular`, `countable_setOf_isSubdirectProduct_of_isRegular`, `isMulFG_of_isUnionOfGroups`, `countable_subsemigroup_of_isUnionOfGroups` |
| [`NonRegularDirect.lean`](Papers/arxiv_2404_18122/NonRegularDirect.lean) | Section 4 (`sec:notreg`, `pro:nonreg`, `cl:JPM`–`cl:phimx`, lines 403–632) | `exists_minimal_nonregular_greenJPoset`, `lowerIdeal`, `classSet`, `upperCompl`, `subdirectPM`, `isSubdirectProduct_subdirectPM`, `greenJ_subdirectPM_iff`, `mulEquiv_subdirectPM_zero_layer`, `mulEquiv_subdirectPM_ideal_layer`, `mulEquiv_subdirectPM_posK_layer`, `mulEquiv_subdirectPM_ideal_fst`, `mulEquiv_subdirectPM_K_fst`, `eq_of_mulEquiv_subdirectPM`, `not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular`, `not_countable_setOf_isSubdirectProduct_of_not_isRegular` |
| [`Conclusion.lean`](Papers/arxiv_2404_18122/Conclusion.lean) | Main Theorem (`thm:main`, lines 147–158) & Section 5 (`co:subs` and $\mathbb{N} \times S$ vs $\mathbb{Z} \times S$ corollary, lines 634–690) | `mainTheorem_tfae`, `isRegular_iff_countable_isSubdirectProduct`, `isRegular_iff_countable_quotient_isSubdirectProduct`, `isUnionOfGroups_tfae`, `isUnionOfGroups_iff_countable_subsemigroup`, `isUnionOfGroups_iff_countable_quotient_isoSetoid`, `isUnionOfGroups_pnat_tfae`, `isUnionOfGroups_nat_tfae`, `countable_quotient_isoSetoid_pnat_iff_int`, `countable_quotient_isoSetoid_nat_iff_int`, `brandt_unit_fin2_regular_noncompletely_regular_witness`, `zmod_two_completely_regular_witness`, `finMonogenic_two_one_nonregular_witness` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.GroupTheory.Semigroup.Subdirect PaperLib.GroupTheory.Semigroup.FiniteStructure PaperLib.NumberTheory.NumericalSemigroup.IntSubsemigroup Papers.arxiv_2404_18122
lake exe runLinter --no-build PaperLib.GroupTheory.Semigroup.Subdirect PaperLib.GroupTheory.Semigroup.FiniteStructure PaperLib.NumberTheory.NumericalSemigroup.IntSubsemigroup Papers.arxiv_2404_18122
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2404_18122
```
