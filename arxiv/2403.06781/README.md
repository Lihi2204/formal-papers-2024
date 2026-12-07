# Weak Multiset Sequenceability and Weak BHR Conjecture (`arXiv:2403.06781`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simone Costa, *Weak multiset sequenceability and weak BHR conjecture* (`arXiv:2403.06781`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no external axioms, megatheorems, or open-conjecture hypotheses are assumed.

## Source & Attribution

- **Title**: *Weak multiset sequenceability and weak BHR conjecture*
- **Author(s)**: Simone Costa
- **Copyright**: Copyright © 2024 Simone Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06781 (`arXiv:2403.06781v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, propositions, and theorems from `main.tex` are formalized faithfully for arbitrary (not necessarily abelian) additive groups `G`:

- **Section 1 & Background**:
  - `Sequenceable.prefixSum`, `Sequenceable.HasTWeakPartialSum`, `Sequenceable.IsAddTWeakSubsetSequenceable`, and `Sequenceable.IsAddTWeakMultisetSequenceable` in `PaperLib.GroupTheory.Sequenceable.WeakSequenceable`.
  - `Sequenceable.exists_subset_no_subsum_zero` and `Sequenceable.HasTWeakPartialSum.exists_extend_inj` in `PaperLib.GroupTheory.Sequenceable.ZeroSumRamsey` (proved from two-color hypergraph Ramsey numbers `Finset.exists_isHypergraphRamsey₂`).
  - `Papers.arxiv_2403_06781.cayleyMultisetGraph`, `IsMultisetRealization`, `HasTWeakWalk`, `IsTWeakMultisetRealization`, and `walkGlue` in `Papers/arxiv_2403_06781/Defs.lean`.
- **Section 2 (Multiset Weak Sequenceability)**:
  - `prop_ramsey`, `prop_fix1` (two-stage greedy absorption in `G` with prime divisors `> t`), and `prop_fix2` (`GreedyFix.lean`).
  - `prop_fix3` (proved via exact finite double counting over bijections onto the remaining subset), `thm_main1`, and `thm_mainII` (`ProbabilisticExt.lean`).
- **Section 3 (Weak BHR Conjecture)**:
  - `lem_walk1` and `prop_walk2` / `prop_walk2_zero` for two-element multisets in finite groups with prime divisors `> t * (2 * t + 1)` (`WalkTwoElem.lean`).
  - `thm_walk3` combining `thm_mainII` (large support) with sequential `walkGlue` over two-element realizations (high multiplicity), plus `exists_nonabelian_joint_witness` on finite non-abelian Heisenberg groups and `concrete_prop_walk2_witness_zmod_seven` (`WeakBHR.lean`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_06781.lean` | Top-level module import export |
| `Papers/arxiv_2403_06781/Defs.lean` | Prime-divisor order/injectivity helpers, `cayleyMultisetGraph`, `IsMultisetRealization`, `HasTWeakWalk`, `walkGlue` |
| `Papers/arxiv_2403_06781/GreedyFix.lean` | `prop_ramsey`, `prop_fix1`, `prop_fix2` |
| `Papers/arxiv_2403_06781/ProbabilisticExt.lean` | `prop_fix3`, `thm_main1`, `thm_mainII` |
| `Papers/arxiv_2403_06781/WalkTwoElem.lean` | `lem_walk1`, `prop_walk2_zero`, `prop_walk2` |
| `Papers/arxiv_2403_06781/WeakBHR.lean` | `thm_walk3`, `exists_nonabelian_joint_witness`, `concrete_prop_walk2_witness_zmod_seven` |
| `## Formalization Notes` | Formalization notes (`None.`) |

## Source Correspondence

| Source Label (`main.tex`) | Lean Declaration |
|:--- |:--- |
| `\label{th:main1}` (`main.tex:109`) | `Papers.arxiv_2403_06781.thm_main1` |
| `\label{Ramsey}` (`main.tex:127`) | `Papers.arxiv_2403_06781.prop_ramsey` |
| `\label{fix1}` (`main.tex:131`) | `Papers.arxiv_2403_06781.prop_fix1` |
| `\label{fix2}` (`main.tex:153`) | `Papers.arxiv_2403_06781.prop_fix2` |
| `\label{fix3}` (`main.tex:161`) | `Papers.arxiv_2403_06781.prop_fix3` |
| `\label{thm:mainII}` (`main.tex:197`) | `Papers.arxiv_2403_06781.thm_mainII` |
| `\label{walk1}` (`main.tex:215`) | `Papers.arxiv_2403_06781.lem_walk1` |
| `\label{walk2}` (`main.tex:228`) | `Papers.arxiv_2403_06781.prop_walk2`, `Papers.arxiv_2403_06781.prop_walk2_zero` |
| `\label{walk3}` (`main.tex:266`) | `Papers.arxiv_2403_06781.thm_walk3` |
