# Elementary Real Analysis Without Compactness Argument (`arXiv:2410.19376v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Claude-Alain Faure's paper *Elementary real analysis without compactness argument* (`arXiv:2410.19376v2`), proving ten classical theorems of single-variable real analysis via two interval-induction principles rather than compactness, Heine–Borel, or nested-interval bisection arguments.

## Formalization Notes

No mathematical discrepancies or statement discrepancies were encountered in Claude-Alain Faure, *Elementary real analysis without compactness argument* (`arXiv:2410.19376v2`, `main.tex`).

### Formalization Notes

1. **Interval endpoint ordering**: In `main.tex`, closed intervals `[a, b]` follow the standing convention `a < b` (so half-open intervals `(a, b]` and `[a, b)` are nonempty and tagged partitions `a = a₀ < a₁ < ⋯ < aₙ = b` have `n ≥ 1`). In Lean, this standing hypothesis is made explicit as `hab : a < b` in `first_key_lemma` and `cousin_theorem`, and as the slightly weaker `hab : a ≤ b` in `second_key_lemma`, `theorem_1`, and `theorem_2`.
2. **Extended-real Dini derivatives**: In `main.tex` (lines 251–256), the lower left and upper right Dini derivatives `\underline{D}_- f(s)` and `\overline{D}_+ f(s)` are defined via iterated suprema and infima of difference quotients. In `FunctionsAndDini.lean`, `lowerLeftDiniDeriv` and `upperRightDiniDeriv` take values in `EReal` (`[-∞, +∞]`), preserving the exact order comparisons `> 0` and `≥ 0` even when difference quotients are unbounded.

## Source & Attribution

- **Title**: *Elementary real analysis without compactness argument*
- **Author(s)**: Claude-Alain Faure
- **Copyright**: Copyright © 2024 Claude-Alain Faure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19376 (`arXiv:2410.19376v2`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, key lemmas, theorems, and corollaries of `arXiv:2410.19376v2` (`main.tex`, lines 1–601) are formalized inside `namespace Papers.arxiv_2410_19376` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each proof follows the paper's interval-induction strategy using the First and Second key-lemmas rather than appealing to Mathlib's compactness theorems.

## Module & Declaration Index

| Source item (`main.tex`) | Module | Lean declaration |
|:--- |:--- |:--- |
| First key-lemma (lines 62–90) | `Papers/arxiv_2410_19376/KeyLemmas.lean` | `Papers.arxiv_2410_19376.first_key_lemma` |
| Second key-lemma (lines 105–126) | `Papers/arxiv_2410_19376/KeyLemmas.lean` | `Papers.arxiv_2410_19376.second_key_lemma` |
| Theorem 1 (lines 132–147) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.theorem_1` |
| Theorem 2 (lines 153–170) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.theorem_2` |
| Theorem 3 (lines 176–200) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.theorem_3` |
| Theorem 4 (lines 206–233) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.theorem_4` |
| Lower left Dini derivative (line 251) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.lowerLeftDiniDeriv` |
| Upper right Dini derivative (line 255) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.upperRightDiniDeriv` |
| Corollary 1 (lines 240–257) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.corollary_1` |
| Corollary 2 (lines 263–278) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.corollary_2` |
| Heine's theorem (lines 284–308) | `Papers/arxiv_2410_19376/FunctionsAndDini.lean` | `Papers.arxiv_2410_19376.heine_theorem` |
| Definition (1)–(3): gauge, tagged partition, `δ`-fine (lines 322–332) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `IsGaugeOn`, `TaggedPartition`, `TaggedPartition.IsDeltaFine` |
| Cousin's theorem (lines 338–357) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `Papers.arxiv_2410_19376.cousin_theorem` |
| Dini's theorem (lines 369–394) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `Papers.arxiv_2410_19376.dini_theorem` |
| Heine–Borel theorem (lines 400–420) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `Papers.arxiv_2410_19376.heine_borel_theorem` |
| Bolzano–Weierstrass theorem (lines 426–443) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `Papers.arxiv_2410_19376.bolzano_weierstrass_theorem` |
| Cantor's intersection theorem (lines 449–468) | `Papers/arxiv_2410_19376/CousinAndCompactness.lean` | `Papers.arxiv_2410_19376.cantor_intersection_theorem` |
| Umbrella re-export | `Papers/arxiv_2410_19376.lean` | Re-exports all modules above |
