# Formalization of `arXiv:2407.17051v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization of `arXiv:2407.17051v1` (`main.tex`) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Combinatorics.Digraph.*` and `PaperLib.Combinatorics.SimpleGraph.*`), with all paper declarations isolated inside `namespace Papers.arxiv_2407_17051` (every theorem, lemma, corollary, and repaired observation proved under standard Lean axioms, and Section 5's open Conjecture `\ref{ctrees}` formalized as the predicate `ConjectureTrees : Prop`).

## Formalization Notes

Statement discrepancy and proof-step note for `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`; Ai, Gutin, Lei, Yeo, and Zhou, *Number of Subgraphs and Their Converses in Tournaments and New Digraph Polynomials*). All declarations below live in `namespace Papers.arxiv_2407_17051`.

### Note 1 — Section 2, Unlabelled Observation (`f_T(D) = f_T(D + (u, v))`)

1. **Source location**: `main.tex` (`arXiv:2407.17051v1`), lines 124–127 (unlabelled Observation in Section 2).
2. **Counterexample**: The source states $f_T(D) = f_T(D + (u, v))$ for non-adjacent vertex-transitive vertices $u, v$ of an orgraph $D$ (and in line 124 states a 1-to-1 correspondence between copies of $D$ and $D + (u, v)$). While *labeled* embeddings satisfy $\mathrm{ism}(D, T) = 2\,\mathrm{ism}(D + (u, v), T)$, *unlabeled* subdigraph counts $f_T$ satisfy $2\,f_T(D + (u, v))\,\mathrm{aut}(D + (u, v)) = f_T(D)\,\mathrm{aut}(D)$, so $f_T(D) \ne f_T(D + (u, v))$ whenever $\mathrm{aut}(D + (u, v)) \ne \mathrm{aut}(D) / 2$ and $f_T(D) > 0$. Specifically, on the connected 4-vertex oriented tree `D = orientedStar 3 3` ($\overrightarrow{K}^3_{1,3}$ on `Option (Fin 3)`, with `maxTotalDegree D = 3` and $3$ arcs), the leaves `u = some 0` and `v = some 1` are distinct, non-adjacent, and vertex-transitive (`Equiv.optionCongr (Equiv.swap 0 1)`), yet in the transitive 4-tournament `T = ofLinearOrder (inferInstance : LinearOrder (Fin 4))` one has $\mathrm{aut}(D) = 6$, $\mathrm{aut}(D + (u, v)) = 1$, $\mathrm{ism}(D, T) = 6$, and $\mathrm{ism}(D + (u, v), T) = 3$, giving $f_T(D) = 1 \ne 3 = f_T(D + (u, v))$.
3. **Lean 4 counterexample and formalization**: [`erratum_obs1_subdigraphCount_insertArc_false`](Papers/arxiv_2407_17051/BridgeMirror.lean#L781-L942).
4. **Sharp amended theorems**: [`two_mul_ismCount_insertArc`](Papers/arxiv_2407_17051/BridgeMirror.lean#L947-L950) ($2\,\mathrm{ism}(D + (u, v), T) = \mathrm{ism}(D, T)$) and [`two_mul_subdigraphCount_mul_autCount_insertArc`](Papers/arxiv_2407_17051/BridgeMirror.lean#L957-L963) ($2\,f_T(D + (u, v))\,\mathrm{aut}(D + (u, v)) = f_T(D)\,\mathrm{aut}(D)$).

---

#### Proof-Step Note (Theorem Statement Holds Unmodified)

- **Section 4, Theorem `\label{doublestar}`, Case 3 (`main.tex` in `arXiv:2407.17051v1`, lines 382–385)**: Theorem `\label{doublestar}` holds exactly as stated without hypothesis changes. Within its Case 3 proof ($d^-(u) < d^+(v)$ with $1 \le d^-(u)$), reversing $(v_1, v_{d^-(u)+1})$ in the transitive tournament satisfies $f_{T'}(D) = f_T(D) - a$ when $2 \le d^-(u)$, whereas for $d^-(u) = 1$ swapping $v_1$ and $v_2$ produces $a$ compensating copies ($f_{T'}(D) = f_T(D) = f_{T'}(-D)$). [`DoubleStar.lean`](Papers/arxiv_2407_17051/DoubleStar.lean#L40-L49) handles both regimes by reversing $(v_1, v_{d^-(u)+1})$ when $2 \le d^-(u)$ and $(v_1, v_{d^+(v)+1})$ when $d^-(u) = 1$.

## Source & Attribution

- **Title**: *Number of Subgraphs and Their Converses in Tournaments and New Digraph Polynomials*
- **Author(s)**: Jiangdong Ai, Gregory Gutin, Hui Lei, Anders Yeo, Yacong Zhou
- **Copyright**: Copyright © 2025 Jiangdong Ai, Gregory Gutin, Hui Lei, Anders Yeo, Yacong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17051 (`arXiv:2407.17051v1`); DOI: https://doi.org/10.1002/jgt.23257; Journal of Graph Theory (Rank #106)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Open conjecture handling**: Conjecture `\ref{ctrees}` (Section 5) is formalized as the predicate `Papers.arxiv_2407_17051.ConjectureTrees : Prop`. Conditional branching consequences take `(hconj : ConjectureTrees)` explicitly, while the sufficiency direction (`isConverseInvariant_of_antiAut_or_isBridgeMirrorFromPath`) and the diameter-`≤ 3` case (`conjectureTrees_of_diam_le_three`) are proved unconditionally.
- **Formalization notes**: Section 2's unlabelled Observation ($f_T(D) = f_T(D + (u, v))$) omits the automorphism-group ratio when $\mathrm{aut}(D + (u, v)) \ne \mathrm{aut}(D) / 2$; a compiling connected-tree counterexample (`orientedStar 3 3`) and the sharp repaired labeled/unlabeled identities are recorded in `## Formalization Notes` (along with an internal proof-branch repair for Case 3 of Theorem `\ref{doublestar}` when $d^-(u) = 1$).

## Module Layout

- [`Papers/arxiv_2407_17051.lean`](Papers/arxiv_2407_17051/): root umbrella module exporting all six paper modules.
- [`BridgeMirror.lean`](Papers/arxiv_2407_17051/BridgeMirror.lean): Section 1 maximum total degree & oriented stars (`maxTotalDegree`, `orientedStar`); Section 2 bridge-mirror operation (`bridgeMirror`), Figure `\ref{fig:2}` witness (`figTwoDigraph`), Observation `\ref{obs:2}`, Lemma `\ref{obs:4}`, Section 2 Corollary for `k ≥ 3`, and the disproof/repair of Section 2's unlabelled Observation.
- [`TreeAndCycle.lean`](Papers/arxiv_2407_17051/TreeAndCycle.lean): out-branchings & in-branchings (`IsOutBranching`, `IsInBranching`), 3-leaf tree bound, shortest chordless cycle extraction, strongly connected tournament `strongTournamentFin`, and diameter-`≤ 2` / diameter-`3` tree decompositions.
- [`Polynomial.lean`](Papers/arxiv_2407_17051/Polynomial.lean): degree sequence polynomial (`degSeqPoly`), random tournament `T_p` expectation formulas (`\ref{Ism}`, `\ref{infi}`), Theorem `\ref{lem: polyn}`, Corollary `\ref{cor:sources and sinks}`, Theorem `\ref{thm:1}`, `c_1(D) = 0`, Eq. `\ref{cod:c3}`, Eq. `\ref{cod:cd}`, Eq. `\ref{cod:cd2}`, and Corollary `\ref{cor3.6}`.
- [`RegularAndMaxDegThree.lean`](Papers/arxiv_2407_17051/RegularAndMaxDegThree.lean): degree sequence multisets (`degSeq`, `outDegSeq`, `inDegSeq`), El Sahili–Ghazo Hanna Theorem `\ref{thm:SH}` (complementing `Digraph.IsOrientationOf.isConverseInvariant_of_maxDegree_le_two` in `PaperLib.Combinatorics.Digraph.SubdigraphCount`), Section 3 Regular-Graph Theorem (generalized to arbitrary `d : ℕ`), and Theorem `\ref{Thm:1}`.
- [`DoubleStar.lean`](Papers/arxiv_2407_17051/DoubleStar.lean): Theorem `\ref{doublestar}` classifying converse-invariant non-path trees of diameter `3`, including the Case 3 (`d^-(u) = 1`) proof repair.
- [`TreesDiamThree.lean`](Papers/arxiv_2407_17051/TreesDiamThree.lean): Corollary `\ref{star}`, Theorem `\ref{tree3}`, Section 5 recursive bridge-mirror closure (`IsBridgeMirrorFromPath`), `ConjectureTrees` (unconditional sufficiency, diameter-`≤ 3` verification, and conditional branching consequences), and joint intended-domain non-vacuity witnesses.
