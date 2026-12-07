# Extremal Digraphs Containing at Most $t$ Paths of Length 2 with the Same Endpoints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zejun Huang and Zhenhua Lyu, *"Extremal digraphs containing at most $t$
paths of length 2 with the same endpoints"* (`arXiv:2406.16101v2`).

## Formalization Notes

The notes below record verified statement discrepancies encountered while formalizing Zejun Huang and
Zhenhua Lyu, *Extremal digraphs containing at most $t$ paths of length 2 with the same endpoints*,
`arXiv:2406.16101v2` (`pk20240623.tex`).

> **Compiled numbering note:** In `pk20240623.tex` (lines 29–36), `\newtheorem{problem}[theorem]{Problem}`
> and `\newtheorem{lemma}[theorem]{Lemma}` share the `theorem` counter, so the compiled environments
> in `arXiv:2406.16101v2` are numbered sequentially as **Problem 1**, **Theorem 2** (TeX label `th1`),
> **Lemma 3** (TeX label `lemma03`), **Lemma 4** (TeX label `le7`), **Lemma 5** (TeX label `le9`), and
> **Lemma 6** (TeX label `le12`).

---

### 1. Small-Order Parameter Range $n \ge t + 6$ in Lemma 3

- **Source location**: `arXiv:2406.16101v2`, Section 2, Lemma 3 (Eq. (2.2), `pk20240623.tex`,
  lines 186–225).
- **Source statement**: For integers $t \ge 2$ and $n \ge t + 6$,
  $$\mathrm{ex}(n, P_{t+1, 2}) \ge \phi(n, t),$$
  where
  $$g(n, t) = \left\lceil \frac{n + t}{2} \right\rceil \left\lfloor \frac{n - t}{2} \right\rfloor
    + tn + 1, \qquad
    \phi(n, t) = \begin{cases}
      g(n, t) - 1, & \text{if } \lfloor (n - t)/2 \rfloor \text{ is even,} \\
      g(n, t), & \text{if } \lfloor (n - t)/2 \rfloor \text{ is odd.}
    \end{cases}$$
- **Note**:
  1. **Construction boundary in the proof (lines 202–210)**: When $\lfloor (n - t)/2 \rfloor$ is
     odd and $\lfloor (n - t - 1)/2 \rfloor$ is even — in particular at the boundary $n = t + 6$,
     where $\lfloor (n - t)/2 \rfloor = 3$ and $\lfloor (n - t - 1)/2 \rfloor = 2$ — the proof
     constructs the 6-part digraph family $D_2$ with
     $|U_1| = \lfloor (n - t)/2 \rfloor - 1$ and $|U_2| = \lfloor (n - t - 1)/2 \rfloor$, and
     requires in condition (iv) (line 209) that each vertex in $U_1$ have $t$ distinct predecessors
     in $U_2$. Because $|U_1| \ge 2$ is nonempty whenever $n \ge t + 6$, selecting $t$ distinct
     predecessors in $U_2$ requires $|U_2| \ge t$, i.e., $\lfloor (n - t - 1)/2 \rfloor \ge t$
     ($n \ge 3t + 1$ in general, and $n \ge 3t + 2$ in the parity subcase of $D_2$; at $t = 2$,
     $3t + 2 = 8 = t + 6$, explaining why $n \ge t + 6$ suffices for $t = 2$).
  2. **Failure of the inequality at $n = t + 6$ for every $t \ge 7$**: At $n = t + 6$,
     $\lfloor (n - t)/2 \rfloor = 3$ is odd and $\phi(t + 6, t) = g(t + 6, t) = t^2 + 9t + 10$. Let
     $D = (V, A)$ be any strict (loopless, simple) $P_{t+1, 2}$-free digraph on $n = t + 6$
     vertices, and denote the missing out- and in-degrees of $u \in V$ by
     $o(u) = (n - 1) - d^+(u) = (t + 5) - d^+(u)$ and $i(u) = (t + 5) - d^-(u)$. For any distinct
     vertices $u \ne v$, $P_{t+1, 2}$-freeness gives $|N^+(u) \cap N^-(v)| \le t$ inside the
     $(t + 4)$-element set $V \setminus \{u, v\}$, which forces $o(u) + i(v) \ge 4$ when
     $uv \in A(D)$ and $o(u) + i(v) \ge 6$ when $uv \notin A(D)$. Partitioning $V$ by missing
     degree values $0, 1, 2, 3, \ge 4$ shows that the total number of missing arcs
     $m(D) = n(n - 1) - |A(D)|$ satisfies $3 \, m(D) \ge 8(t + 6)$, equivalently
     $$3 \, |A(D)| \le (t + 6)(3t + 7) = 3t^2 + 25t + 42.$$
     For every integer $t \ge 7$, $3t^2 + 25t + 42 < 3t^2 + 27t + 30 = 3 \, \phi(t + 6, t)$, so
     $$\mathrm{ex}(t + 6, P_{t+1, 2}) \le \left\lfloor \frac{(t + 6)(3t + 7)}{3} \right\rfloor
       < \phi(t + 6, t).$$
     At the smallest witness $(t, n) = (7, 13)$, $\phi(13, 7) = 122$, whereas every strict
     $P_{8, 2}$-free digraph on $13$ vertices has at most $\lfloor 13 \cdot 28 / 3 \rfloor = 121$
     arcs (with $42 \le \mathrm{ex}(13, P_{8, 2}) \le 121$).
  3. **Downstream scope**: Lemma 6 and Theorem 2 assume $t \ge 2$
     and $n \ge \max\{t^3 + 4t^2 + 3t + 4, 17t^2 / 2 + 30t + 27\}$, which implies $n \ge 3t + 2$
     for all $t \ge 2$ (at $t = 2$, $n \ge 121 > 8$). Thus the main structural lemma and the main
     Turán theorem of `arXiv:2406.16101v2` are completely unaffected.
- **Formalized counterexamples** (`Papers/arxiv_2406_16101/Counterexample.lean`):
  - `Papers.arxiv_2406_16101.three_mul_arcCount_le_of_card_eq_add_six`: proves
    `3 * D.arcCount ≤ (t + 6) * (3 * t + 7)` for every strict `multiTwoPath (t + 1)`-free digraph
    `D` on `t + 6` vertices (`1 ≤ t`).
  - `Papers.arxiv_2406_16101.extremalNumber_add_six_lt_phiBound` and
    `Papers.arxiv_2406_16101.not_phiBound_le_extremalNumber_add_six`: prove
    `extremalNumber (t + 6) (multiTwoPath (t + 1)) < phiBound (t + 6) t` (and its negated `≤` form)
    for every `t ≥ 7`.
  - `Papers.arxiv_2406_16101.extremalNumber_thirteen_multiTwoPath_eight_le`,
    `Papers.arxiv_2406_16101.forty_two_le_extremalNumber_thirteen_multiTwoPath_eight`,
    `Papers.arxiv_2406_16101.phiBound_thirteen_seven`, and
    `Papers.arxiv_2406_16101.not_phiBound_thirteen_seven_le_extremalNumber`: prove at $(t, n) =
    (7, 13)$ that `42 ≤ extremalNumber 13 (multiTwoPath 8) ≤ 121`, `phiBound 13 7 = 122`, and
    `¬ phiBound 13 7 ≤ extremalNumber 13 (multiTwoPath 8)`.
  - `Papers.arxiv_2406_16101.not_forall_phiBound_le_extremalNumber_of_add_six_le`: directly refutes
    `∀ n t : ℕ, 2 ≤ t → t + 6 ≤ n → phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))`.
- **Formalized repaired lower bounds** (`Papers/arxiv_2406_16101/LowerBound.lean`):
  - `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_ge`: proves
    `phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))` for all integers `2 ≤ t` and
    `3 * t + 1 ≤ n` (the exact order threshold at which all three constructions `lowerFamilyD1`,
    `lowerFamilyD2`, and `lowerFamilyD3` satisfy `|U₂| ≥ t` across all parities).
  - `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_two`: recovers the unmodified `8 ≤ n`
    ($n \ge t + 6$) lower bound at `t = 2`.
  - `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_mainThreshold`: deduces
    `phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))` for all `2 ≤ t` and
    `mainThreshold n t`.

## Source & Attribution

- **Title**: *Extremal digraphs containing at most $t$ paths of length 2 with the same endpoints*
- **Authors**: Zejun Huang and Zhenhua Lyu
- **Copyright**: Copyright © 2024 Zejun Huang, Zhenhua Lyu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2406.16101v2 (`arXiv:2406.16101v2`, posted 2024-06-23; TeX source
  `pk20240623.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2406_16101.lean`
  and `Papers/arxiv_2406_16101/*.lean`) and companion documentation (`Papers/arxiv_2406_16101/README.md`)
  are an AI-generated adaptation and translation of the
  mathematical definitions, constructions, lemmas, and proofs of `arXiv:2406.16101v2` into Lean 4
  (contributed under Apache-2.0). No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

---

## Scope & Verification Summary

- **Axiomatic foundation**: Proved in Lean 4 (`v4.36.0`) under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external
  `megatheorem` axioms.
- **Coverage of `arXiv:2406.16101v2`**: Every compiled definition, digraph construction, lemma, and
  theorem in Sections 1 and 2 of `pk20240623.tex` is formalized over canonical finite strict
  directed graphs (`Digraph V` equipped with `Digraph.IsLoopless` and forbidden subdigraph
  `Digraph.multiTwoPath (t + 1)`), building on general extremal digraph infrastructure in
  `PaperLib/Combinatorics/Digraph/Extremal.lean`.
- **Small-order boundary note (Lemma 3)**: Lemma 3 in `arXiv:2406.16101v2`
  states $\mathrm{ex}(n, P_{t+1, 2}) \ge \phi(n, t)$ for $t \ge 2$ and $n \ge t + 6$, whereas
  construction $D_2$ in its proof sets $|U_2| = \lfloor (n - t - 1)/2 \rfloor$ and selects $t$
  predecessors in $U_2$ for each vertex of $U_1$ (requiring $|U_2| \ge t$). `Counterexample.lean`
  proves that for every $t \ge 7$ at $n = t + 6$, $\mathrm{ex}(t + 6, P_{t+1, 2}) < \phi(t + 6, t)$
  (with $\mathrm{ex}(13, P_{8, 2}) \le 121 < 122 = \phi(13, 7)$ at $t = 7$), while
  `LowerBound.lean` proves the lower bound for all $t \ge 2$ and $n \ge 3t + 1$ (where all three
  families $D_1, D_2, D_3$ satisfy $|U_2| \ge t$), for $t = 2$ and $n \ge 8$, and under the
  threshold of Theorem 2. See `## Formalization Notes` for details.
- **Concluding Remark conjecture**: The paper's concluding remark (line 591) conjecturing
  $\mathrm{ex}(n, P_{t+1, 2}) = g(n, t) - 1$ when $\lfloor (n - t)/2 \rfloor$ is even is formalized
  as the unassumed proposition `Digraph.EvenParityTwoPathTuranConjecture` (in
  `PaperLib/Combinatorics/Digraph/Extremal.lean`), together with the equivalence
  `Papers.arxiv_2406_16101.evenParityTwoPathTuranConjecture_iff_turanBoundG` and conditional
  extremality corollary `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD1_of_conjecture`.

---

## Mathematical Overview

For $k \ge 1$, let $P_{k, 2}$ (`Digraph.multiTwoPath k`) denote the directed graph on $k + 2$
vertices consisting of $k$ internally disjoint directed $2$-paths with a common initial vertex and
a common terminal vertex. For $n \ge 1$, the strict-digraph Turán number $\mathrm{ex}(n, P_{k, 2})$
(`Digraph.extremalNumber n (Digraph.multiTwoPath k)`) is the maximum arc count $|A(D)|$ over all
$n$-vertex loopless simple digraphs $D$ containing no subgraph copy of $P_{k, 2}$, and
$\mathrm{EX}(n, P_{k, 2})$ (`(Digraph.multiTwoPath k).IsStrictFreeExtremal`) is the class of
$n$-vertex loopless $P_{k, 2}$-free digraphs attaining $\mathrm{ex}(n, P_{k, 2})$ arcs.

Define
$$g(n, t) = \left\lceil \frac{n + t}{2} \right\rceil \left\lfloor \frac{n - t}{2} \right\rfloor
  + tn + 1, \qquad
  \phi(n, t) = \begin{cases}
    g(n, t) - 1, & \text{if } \lfloor (n - t)/2 \rfloor \text{ is even,} \\
    g(n, t), & \text{if } \lfloor (n - t)/2 \rfloor \text{ is odd.}
  \end{cases}$$
For integers $t \ge 2$ and
$$n \ge \max\left\{t^3 + 4t^2 + 3t + 4, \; \frac{17}{2}t^2 + 30t + 27\right\},$$
Theorem 2 establishes:
1. If $\lfloor (n - t)/2 \rfloor$ is odd, then $\mathrm{ex}(n, P_{t+1, 2}) = g(n, t)$ (attained by
   the explicit families $D_2$ and $D_3$).
2. If $\lfloor (n - t)/2 \rfloor$ is even, then
   $\mathrm{ex}(n, P_{t+1, 2}) \in \{g(n, t) - 1, g(n, t)\}$ (with $g(n, t) - 1$ attained by $D_1$).

The upper bound rests on Lemma 6: for any extremal digraph
$D \in \mathrm{EX}(n, P_{t+1, 2})$ with $\Delta^+(D) \ge \Delta^-(D)$ in the threshold regime, an
iterative bootstrap coupling the maximum semidegree $\Delta(D)$, the reciprocity counts
$\tau(u) = |N^+(u) \cap N^-(u)|$, the complement successor counts
$\alpha(u) = \max_{w \in V} e(\{w\}, V \setminus N^+(u))$, and two-step directed paths inside
$V \setminus N^+(v)$ proves that:
1. $\alpha(v) \le t$ for every vertex $v$ with $d^+(v) = \Delta(D)$;
2. $\Delta(D) = \lceil (n + t)/2 \rceil$;
3. $\min_{d^+(u) = \Delta(D)} \tau(u) \le t + 1$.

---

## Module Architecture

| File | Description |
|:--- |:--- |
| `PaperLib/Combinatorics/Digraph/Extremal.lean` | General finite strict-digraph Turán numbers (`Digraph.extremalNumber`, `Digraph.IsStrictFreeExtremal`), reverse/isomorphism invariance, parallel $2$-path digraphs `Digraph.multiTwoPath k`, neighborhood-intersection freeness characterizations, exact $P_{1, 2}$ formula $\lfloor n^2 / 4 \rfloor$, and the open even-parity conjecture `Digraph.EvenParityTwoPathTuranConjecture`. |
| `Papers/arxiv_2406_16101/Defs.lean` | Extremal functions `turanBoundG` ($g(n, t)$) and `phiBound` ($\phi(n, t)$), quadratic inequality Eq. (2.1), threshold `mainThreshold`, conjecture equivalence `evenParityTwoPathTuranConjecture_iff_turanBoundG`, local invariants $\tau(u), \alpha(u), \Delta(D)$, and Lemmas 4 and 5. |
| `Papers/arxiv_2406_16101/Counterexample.lean` | Missing-arc double counting at $n = t + 6$ proving $3|A(D)| \le (t + 6)(3t + 7)$ and $\mathrm{ex}(t + 6, P_{t+1, 2}) < \phi(t + 6, t)$ for all $t \ge 7$, plus concrete witness $(t, n) = (7, 13)$. |
| `Papers/arxiv_2406_16101/LowerBound.lean` | Explicit $n$-vertex strict $P_{t+1, 2}$-free constructions `lowerFamilyD1`, `lowerFamilyD2`, `lowerFamilyD3` of size $\phi(n, t)$, proving $\mathrm{ex}(n, P_{t+1, 2}) \ge \phi(n, t)$ for $t \ge 2, n \ge 3t + 1$ (and $t = 2, n \ge 8$). |
| `Papers/arxiv_2406_16101/CrucialLemma.lean` | Bootstrap proof of Lemma 6 strengthened to any strict $P_{t+1, 2}$-free digraph $D$ with $|A(D)| \ge \phi(n, t)$ and $\Delta^+(D) \ge \Delta^-(D)$ (`crucial_of_phiBound_le`). |
| `Papers/arxiv_2406_16101/MainTheorem.lean` | Exact extremal Lemma 6 (`crucial_lemma`, `crucial_lemma_real`), converse symmetry, main Theorem 2 (`extremalNumber_multiTwoPath_succ`), extremality of `lowerFamilyD2` and `lowerFamilyD3`, and concrete witnesses on $121$ and $122$ vertices. |
| `Papers/arxiv_2406_16101.lean` | Top-level paper umbrella re-exporting all modules above. |

---

## Source-to-Lean Correspondence

In `pk20240623.tex` (lines 29–36), `problem` and `lemma` share the `theorem` counter, yielding the
compiled numbering Problem 1, Theorem 2, and Lemmas 3–6 below.

| Source item (`pk20240623.tex`) | Key Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Problem 1 (lines 106–108): $P_{k, 2}$, $\mathrm{ex}(n, P_{k, 2})$, $\mathrm{EX}(n, P_{k, 2})$ | `Digraph.multiTwoPath`, `Digraph.extremalNumber`, `Digraph.IsStrictFreeExtremal`, `Digraph.extremalNumber_multiTwoPath_one` | `PaperLib/Combinatorics/Digraph/Extremal.lean` |
| Unnumbered display $g(n, t)$ (lines 114–117) | `Papers.arxiv_2406_16101.turanBoundG`, `Papers.arxiv_2406_16101.turanBoundG_eq_ceil_mul_floor` | `Defs.lean` |
| Theorem 2 (TeX label `th1`, lines 120–126; Proof, lines 580–589) | `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ`, `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd_floor`, `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even_floor`, `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_odd`, `Papers.arxiv_2406_16101.extremalNumber_multiTwoPath_succ_of_even` | `MainTheorem.lean` |
| Section 2 local invariants $\Delta(D), \tau(u), \alpha(u)$ (lines 142–171) | `Papers.arxiv_2406_16101.maxTotalDegree`, `Papers.arxiv_2406_16101.reciprocityCount`, `Papers.arxiv_2406_16101.complementOutMax` | `Defs.lean` |
| Unnumbered display $\phi(n, t)$ and Eq. (2.1) (TeX label `equ1`, lines 174–184) | `Papers.arxiv_2406_16101.phiBound`, `Papers.arxiv_2406_16101.phiBound_ineq`, `Papers.arxiv_2406_16101.phiBound_ineq_real` | `Defs.lean` |
| Lemma 3 (TeX label `lemma03`, Eq. (2.2), lines 186–225) — constructions & repaired lower bound | `Papers.arxiv_2406_16101.lowerFamilyD1`, `Papers.arxiv_2406_16101.lowerFamilyD2`, `Papers.arxiv_2406_16101.lowerFamilyD3`, `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_ge`, `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_two`, `Papers.arxiv_2406_16101.phiBound_le_extremalNumber_of_mainThreshold` | `LowerBound.lean` |
| Lemma 3 (TeX label `lemma03`) — small-order boundary counterexamples ($t \ge 7, n = t + 6$) | `Papers.arxiv_2406_16101.extremalNumber_add_six_lt_phiBound`, `Papers.arxiv_2406_16101.not_phiBound_thirteen_seven_le_extremalNumber`, `Papers.arxiv_2406_16101.not_forall_phiBound_le_extremalNumber_of_add_six_le` | `Counterexample.lean` |
| Lemma 4 (TeX label `le7`, Eq. (2.3), lines 253–262) | `Papers.arxiv_2406_16101.arcCountBetween_le_mul_of_not_mem` | `Defs.lean` |
| Lemma 5 (TeX label `le9`, lines 265–270) | `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_mem_compl`, `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_ne` | `Defs.lean` |
| Lemma 6 (TeX label `le12`, lines 276–575) | `Papers.arxiv_2406_16101.crucial_lemma`, `Papers.arxiv_2406_16101.crucial_lemma_real`, `Papers.arxiv_2406_16101.sInf_reciprocityCount_maxTotalDegree_le`, `Papers.arxiv_2406_16101.crucial_of_phiBound_le` | `CrucialLemma.lean`, `MainTheorem.lean` |
| Concluding Remark (line 591) | `Digraph.EvenParityTwoPathTuranConjecture`, `Papers.arxiv_2406_16101.evenParityTwoPathTuranConjecture_iff_turanBoundG`, `Papers.arxiv_2406_16101.isStrictFreeExtremal_lowerFamilyD1_of_conjecture` | `PaperLib/Combinatorics/Digraph/Extremal.lean`, `Defs.lean`, `MainTheorem.lean` |

---

## Concrete Benchmarks and Non-Vacuity Witnesses

`MainTheorem.lean` instantiates the threshold and extremal formulas on concrete finite digraphs at
the minimum admissible orders for $t = 2$ (where $\max\{34, 121\} = 121$):

- **Sharp threshold boundary**: `mainThreshold_121_two` (`mainThreshold 121 2`) and
  `not_mainThreshold_120_two` (`¬ mainThreshold 120 2`).
- **Exact odd-parity evaluation ($n = 121, t = 2$)**: `extremalNumber_121_multiTwoPath_three` proves
  $\mathrm{ex}(121, P_{3, 2}) = 3901$, `isStrictFreeExtremal_lowerFamilyD3_121_two` proves that the
  explicit construction `lowerFamilyD3 121 2` is strict-free extremal, and
  `exists_extremal_fin_121_witness` exhibits $D : \mathrm{Digraph}\;(\mathrm{Fin}\;121)$ jointly
  satisfying all hypotheses and conclusions of Lemma 6 (`|A(D)| = 3901`, $\Delta(D) = 62$,
  $\alpha(v) \le 2$ for $d^+(v) = 62$, and $\min_{d^+(v) = 62} \tau(v) \le 3$).
- **Two-value even-parity evaluation ($n = 122, t = 2$)**: `extremalNumber_122_multiTwoPath_three_mem`
  proves $\mathrm{ex}(122, P_{3, 2}) \in \{3964, 3965\}$.
