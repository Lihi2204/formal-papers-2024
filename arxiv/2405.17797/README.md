# Lean 4 Formalization of `arXiv:2405.17797`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dania Mezher and Moussa Daamouch, *"A note on the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs"* (`arXiv:2405.17797v1`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

Formalized source: Dania Mezher and Moussa Daamouch, *A note on the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs* (`arXiv:2405.17797v1`, submitted 27 May 2024).

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in `main.tex` hold under the paper's standing assumptions (finite nonempty oriented digraphs and positive integer parameter $k \ge 1$). Minor expositional index typos in `main.tex` (lines 198 and 232) are handled directly in the formalization without altering any statement.

## Source & Attribution

- **Title**: *A note on the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs*
- **Author(s)**: Dania Mezher, Moussa Daamouch
- **Copyright**: Copyright © 2024 Dania Mezher, Moussa Daamouch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17797 (`arXiv:2405.17797v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and lemma builds strictly under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited external literature results used in the paper—including Kaneko–Locke's minimum out-degree bound ($\delta^+ \le 6$), the small anti-transitivity cases ($2 \le k \le 6$), and Section 2 requisite lemmas—are proved directly rather than assumed as axioms.
- **Standing Assumptions**: Following Section 1 (`main.tex`, lines 53 and 76), digraphs are finite nonempty oriented digraphs (`[Fintype V] [Nonempty V]`, `D.IsOriented`) and the anti-transitivity parameter $k$ is a positive integer (`1 ≤ k`).
- **Canonical Carriers**: Built on `Digraph` (`PaperLib.Combinatorics.Digraph.Basic`), directed paths and cycles (`PaperLib.Combinatorics.Digraph.DirectedPathCycle`), minimum out-degree/in-degree (`PaperLib.Combinatorics.Digraph.RobustExpander`), and `Digraph.secondOutNeighborSet`, `Digraph.secondOutDegree`, `Digraph.IsSeymourVertex`, and `Digraph.SecondNeighborhoodConjecture` (`PaperLib.Combinatorics.Digraph.SecondNeighborhood`).

## Formalized Results

| Source Location | Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (`lines 53–62, 76`) | $N_D^{++}(v)$, $d_D^{++}(v)$, Seymour vertex, SSNC | `Digraph.secondOutNeighborSet`, `Digraph.secondOutDegree`, `Digraph.IsSeymourVertex`, `Digraph.SecondNeighborhoodConjecture` | `PaperLib.Combinatorics.Digraph.SecondNeighborhood` |
| Section 1 (`lines 47, 54, 62, 76`) | Existence of a Seymour vertex, $k$-anti-transitive, $m$-free, $N_R^+(v)$, $N_{\overline{R}}^+(v)$ | `HasSeymourVertex`, `IsKAntiTransitive`, `IsMFree`, `outNeighborIn`, `outNeighborCompl`, `outDegreeIn`, `outDegreeCompl` | `Defs` |
| Theorem 1.1 (`lines 66–69`) | Kaneko–Locke bound ($\delta^+(D) \le 6 \implies$ Seymour vertex) | `hasSeymourVertex_of_minOutDegree_le_six` | `MinDegreeBound` |
| Section 1 (`line 76`) & Section 2 (`line 132`) | SSNC and Caccetta–Häggkvist triangle corollary for $1 \le k \le 6$ | `hasSeymourVertex_of_isKAntiTransitive_of_le_three`, `hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le`, `hasSeymourVertex_of_isKAntiTransitive_of_le_six`, `exists_cycle_length_three_of_isKAntiTransitive_of_le_six` | `SmallAntiTransitive`, `MainTheorem` |
| Lemma 2.1 (`lines 80–84`) | Sink in $D[N^+(v)]$ yields a Seymour vertex | `seymourVertex_of_outDegree_induce_eq_zero` | `RequisiteResults` |
| Lemma 2.2 (`lines 89–93`) | Directed path in $D[N^+(v)]$ has length $\le k - 2$ | `length_le_of_isDirectedPath_induce_outNeighborSet` | `RequisiteResults` |
| Lemma 2.3 (`lines 98–108`) | Common complementary out-neighborhood pair/triple lower bounds | `le_ncard_commonOutCompl_two`, `le_ncard_commonOutCompl_three` | `RequisiteResults` |
| Proposition 2.1 (`lines 110–114`) | $m$-free with $m \ge \delta^+(D) - 1$ implies Seymour vertex | `hasSeymourVertex_of_isMFree` | `RequisiteResults` |
| Proposition 2.2 (`lines 127–130`) | $\delta^+, \delta^- \ge n/3$ and Seymour vertex implies $C_3$ | `exists_cycle_length_three_of_hasSeymourVertex` | `RequisiteResults` |
| Claim 1, Claim 2, Claim 3 (inside Theorem 3.1) | Disjoint out-neighbor exclusions in Cases 2–3 | `claim_three_one`, `claim_three_two`, `claim_three_three` | `MainCasesPart1`, `MainCasesPart2` |
| Theorem 3.1 (`lines 137–292`) | $k$-anti-transitive and $(k-4)$-free oriented graph has a Seymour vertex ($k \ge 1$) | `hasSeymourVertex_of_isKAntiTransitive_and_isMFree_of_seven_le`, `hasSeymourVertex_of_isKAntiTransitive_and_isMFree` | `MainCases`, `MainTheorem` |
| Corollary 3.1 (`lines 296–299`) | $7$-anti-transitive oriented graph with $\delta^+, \delta^- \ge n/3$ has $C_3$ | `exists_cycle_length_three_of_isSevenAntiTransitive` | `MainTheorem` |
| Intended-domain witnesses | Joint satisfiability of Theorem 3.1 ($C_8[E_7]$) and Corollary 3.1 ($C_3[E_2]$) | `exists_fin_fiftySix_kSeven_antiTransitive_mThree_free_witness`, `exists_fin_six_kSeven_antiTransitive_caccetta_haggkvist_witness` | `MainTheorem` |

## Module Structure

- `Papers/arxiv_2405_17797.lean`: Root umbrella module exporting the main definitions and results.
- `Papers/arxiv_2405_17797/Defs.lean`: Paper-specific predicates (`HasSeymourVertex`, `IsKAntiTransitive`, `IsMFree`), oriented second-neighborhood bridge lemmas, restricted neighborhood/degree APIs (`outNeighborIn`, `outNeighborCompl`, `outDegreeIn`, `outDegreeCompl`), and finite longest-path / cycle-extraction lemmas.
- `Papers/arxiv_2405_17797/RequisiteResults.lean`: Section 2 lemmas and propositions (Lemmas 2.1–2.3, Propositions 2.1–2.2).
- `Papers/arxiv_2405_17797/MinDegreeHelpers.lean`, `MinDegreeSix.lean`, `MinDegreeSixStepA.lean`, `MinDegreeSixKTwo.lean`, `MinDegreeBound.lean`: Direct proof of Kaneko–Locke's theorem (`δ^+(D) ≤ 6` implies a Seymour vertex).
- `Papers/arxiv_2405_17797/SmallAntiTransitiveBase.lean`, `SmallAntiTransitiveSix.lean`, `SmallAntiTransitive.lean`: Direct proofs of Seymour's conjecture for `k`-anti-transitive oriented graphs with `1 ≤ k ≤ 6`.
- `Papers/arxiv_2405_17797/MainCasesPart1.lean`, `MainCasesPart2.lean`, `MainCases.lean`: Section 3 longest-path length analysis (`ℓ ∈ {m, m + 1, m + 2}` and Claims 1–3) for `7 ≤ k` and `7 ≤ δ^+(D)`.
- `Papers/arxiv_2405_17797/MainTheorem.lean`: Final assembly of Theorem 3.1, Corollary 3.1, the `1 ≤ k ≤ 6` corollaries, and concrete non-vacuity witnesses.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2405_17797'
```
