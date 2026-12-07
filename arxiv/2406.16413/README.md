# Counting Polyominoes in a Rectangle $b \times h$ (`arXiv:2406.16413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Louis Marin, *"Counting Polyominoes in a Rectangle
$b \times h$"*, `arXiv:2406.16413v1` (published in EPTCS 403, 2024, pp. 145–149), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies in the compiled LaTeX source of Louis Marin,
*"Counting Polyominoes in a Rectangle $b \times h$"*, `arXiv:2406.16413v1` (EPTCS 403, 2024,
pp. 145–149, `main.tex`), together with their formal counterexamples
and amended formulations in Lean 4.

---

### 1. Section 2, Definition of $\mathcal{T}_b$ — *Non-crossing* Condition (`main.tex`, line 176)

#### Source location and verbatim text

In `main.tex` (`arXiv:2406.16413v1`, Section 2, line 176), the
fourth condition defining the set $\mathcal{T}_b$ of valid row-state triplets $(w, l, r)$ with
$w = w_1 \cdots w_b \in \{0, 1, \dots, \lceil b/2 \rceil\}^b$ is written:

> ***Non-crossing*:** Let $i, j, k, l \in \{1, 2, \dots, \lceil b/2 \rceil\}$ with
> $i < k < j < l$. Then the conditions $w_i = w_j$ and $w_k = w_l$ imply
> $w_i = w_k = w_j = w_l$. This condition comes from the fact that two distinct connected
> components cannot have crossed earlier in $P$.

#### Mathematical analysis of the discrepancy

The prose explanation immediately following the formula makes the intended condition clear: two
distinct connected components of the polyomino prefix cannot cross in the current row of width $b$.
As written on line 176, however, the symbolic formula differs from this condition in two ways:

1. **Missing nonzero guard ($w_i \neq 0$ and $w_k \neq 0$)**:
   In Marin's encoding (lines 154 and 161), the letter $0$ denotes an *empty cell*, whereas
   positive letters in $\{1, \dots, \lceil b/2 \rceil\}$ label connected components of the
   polyomino. Without requiring $w_i \neq 0$ and $w_k \neq 0$, any row-state word in which two
   selected cells from the same connected component alternate with two empty cells
   ($w_i = w_j = c \neq 0$ and $w_k = w_l = 0$ for some $i < k < j < l$) would be forced to satisfy
   $c = w_i = w_k = 0$, excluding valid polyomino row states. In particular, at width $b = 5$,
   Marin's own Figure 1 (`\label{Ex_A5}`, lines 323, 327, and 328) visits the states
   $(10203, \mathbf{T}, \mathbf{T})$ and $(10101, \mathbf{T}, \mathbf{T})$, and the latter has
   $w_1 = w_3 = 1$ and $w_2 = w_4 = 0$ at $1$-based column indices $1 < 2 < 3 < 4$.
2. **Column-index domain $\{1, 2, \dots, \lceil b/2 \rceil\}$ instead of $\{1, 2, \dots, b\}$**:
   In $w = w_1 \cdots w_b$, the subscripts of $w_i, w_k, w_j, w_l$ are column positions in
   $\{1, \dots, b\}$ (whereas $\{1, \dots, \lceil b/2 \rceil\}$ is the set of nonzero component
   labels). By the *Separation* condition (line 173), any two distinct nonzero labels in $w$ must
   be separated by at least one $0$, so four alternating nonzero entries $w_i = w_j \neq w_k = w_l$
   with $i < k < j < l$ require $l - i \ge 6$, i.e. at least $7$ columns ($b \ge 7$; see
   `Papers.arxiv_2406_16413.RowWord.IsSeparated.isNoncrossing_of_le_six`). When $b = 7$,
   $\lceil b/2 \rceil = 4$, and any four indices $1 \le i < k < j < l \le 4$ must be
   $(i, k, j, l) = (1, 2, 3, 4)$, which cannot all be nonzero in a separated word unless they carry
   a single label. Consequently, restricting $i < k < j < l$ to $\{1, \dots, \lceil b/2 \rceil\}$
   fails to exclude genuine crossing words at width $b = 7$ such as $w = 1020102$ (which crosses at
   $1$-based columns $1 < 3 < 5 < 7$, i.e. $0$-based columns $0 < 2 < 4 < 6$). Because $w = 1020102$
   is the unique canonical separated crossing word at $b = 7$ and touches both the left and right
   edges ($w_1 = 1 \neq 0$, $w_7 = 2 \neq 0$, forcing $l = r = \mathbf{T}$), the literal
   $\lceil b/2 \rceil$-bounded condition makes the cardinality of $Q_7$ equal to $626 = 625 + 1$
   rather than Marin's Figure 2 value $|Q_7| = 625$ (line 364) and Equation (1) (lines 352–353).

#### Formal counterexamples and amended statement in Lean 4

In `Papers/arxiv_2406_16413/StateSpace.lean` and `Papers/arxiv_2406_16413/StateCount.lean`
(`0`-indexed over `Fin b`):

- **Machine-checked counterexamples to the literal formulations**:
  - `Papers.arxiv_2406_16413.erratum_noncrossing_noZeroGuard_counterexample_b5`: proves that the
    accepting state $q = (10101, \mathbf{T}, \mathbf{T}) \in Q_5$ (visited in Figure 1, line 323)
    violates `Papers.arxiv_2406_16413.RowWord.IsLiteralNoncrossingNoZeroGuard` at $0$-based
    indices $0 < 1 < 2 < 3$.
  - `Papers.arxiv_2406_16413.erratum_noncrossing_noZeroGuard_bounded_counterexample_b7`: proves
    that even when indices are restricted to $l < \lceil b/2 \rceil$, the accepting state
    $q = (1010101, \mathbf{T}, \mathbf{T}) \in Q_7$ violates the unguarded implication at $0$-based
    indices $0 < 1 < 2 < 3 < \lceil 7/2 \rceil = 4$.
  - `Papers.arxiv_2406_16413.erratum_noncrossing_ceilBound_counterexample_b7`: proves that at the
    minimal crossing width $b = 7$ ($\lceil 7/2 \rceil = 4$), the canonical separated crossing word
    $w = 1020102$ satisfies the *Empty row*, *Inscription*, *Separation*, canonicality, and
    $\lceil b/2 \rceil$-bounded non-crossing
    (`Papers.arxiv_2406_16413.RowWord.IsLiteralNoncrossingBounded`) conditions, yet has crossing
    nonzero components $1$ and $2$ at $0$-based columns $0 < 2 < 4 < 6$.
  - `Papers.arxiv_2406_16413.card_literalBoundedAutomatonState_seven` (`StateCount.lean`): proves
    that under the literal $\lceil b/2 \rceil$-bounded validity predicate
    `Papers.arxiv_2406_16413.IsLiteralBoundedValidStateTuple`, $(1020102, \mathbf{T}, \mathbf{T})$
    is the unique extra canonical state at $b = 7$, yielding cardinality $626 \neq 625$.
- **Amended definition**:
  - `Papers.arxiv_2406_16413.RowWord.IsNoncrossing`: quantifies over all column indices
    $i < k < j < l$ in `Fin b` with nonzero guards `(w i).1 ≠ 0` and `(w k).1 ≠ 0`, concluding
    `w i = w k` whenever `w i = w j` and `w k = w l`. Under this definition, both Theorem 1
    (`Papers.arxiv_2406_16413.acceptedStackEquivInscribedPolyomino` in
    `Papers/arxiv_2406_16413/Bijection.lean`) and Equation (1) / Figure 2
    (`Papers.arxiv_2406_16413.card_automatonState_eq` and
    `Papers.arxiv_2406_16413.card_automatonState_figure2_table` in
    `Papers/arxiv_2406_16413/StateCount.lean`) hold for all $b \in \mathbb{N}$.

## Source & Attribution

- **Title**: Counting Polyominoes in a Rectangle $b \times h$
- **Author**: Louis Marin (UQAM LACIM, Montreal, Canada)
- **Copyright**: Copyright © 2024 Louis Marin, retained under the Creative Commons Attribution 4.0
  International License (`\documentclass[submission,copyright,creativecommons]{eptcs}`).
- **Source**: https://arxiv.org/abs/2406.16413 — formalized version: `arXiv:2406.16413v1`
  (published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 403, 2024,
  pp. 145–149, DOI: `10.4204/EPTCS.403.30`, https://doi.org/10.4204/EPTCS.403.30).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2406_16413/` and
  `Papers/arxiv_2406_16413.lean`, together with this `README.md`, constitute an
  AI-generated formal mathematical adaptation of the source paper `arXiv:2406.16413v1` into Lean 4.
  No endorsement by, or affiliation with, the original author Louis Marin or EPTCS is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, examples, tables, equations, and
theorems in the compiled text of `arXiv:2406.16413v1` (`main.tex`
prior to `\end{document}`, excluding the commented `\begin{comment}...\end{comment}` block on
lines 376–460), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorem axioms or open-conjecture assumptions:

1. **Inscribed polyominoes and binary row stacks (Section 2, lines 144–152)**:
   - Polyominoes are modeled on the square lattice graph `Combinatorics.Grid.gridGraphZ2` via
     `Combinatorics.Grid.IsPolyomino` (`PaperLib/Combinatorics/Grid/Polyomino.lean`).
   - `Papers.arxiv_2406_16413.IsInscribedPolyomino` and
     `Papers.arxiv_2406_16413.InscribedPolyomino b h` define polyominoes contained in
     $\{0, \dots, b - 1\} \times \{0, \dots, h - 1\}$ that touch all four sides of the bounding
     rectangle ($x = 0$, $x = b - 1$, $y = 0$, $y = h - 1$).
   - `Papers.arxiv_2406_16413.PolyominoRow b` ($\Sigma_b = \{u \in \{0, 1\}^b : |u|_1 > 0\}$),
     `Papers.arxiv_2406_16413.polyominoOfStack`, and
     `Papers.arxiv_2406_16413.stackOfPolyomino` formalize the injective encoding of inscribed
     polyominoes as top-to-bottom stacks of $h$ nonempty binary rows.
2. **Row-state triplets $\mathcal{T}_b$, permutation equivalence $\equiv$, and state space $Q_b$
   (Section 2, lines 153–212)**:
   - `Papers.arxiv_2406_16413.maxCompLabel b` ($\lceil b/2 \rceil = (b + 1) / 2$),
     `Papers.arxiv_2406_16413.RowWord b`, and `Papers.arxiv_2406_16413.posSet`
     ($\mathrm{Pos}_a(w)$).
   - `Papers.arxiv_2406_16413.RowWord.IsSeparated`,
     `Papers.arxiv_2406_16413.RowWord.IsNoncrossing` (see `## Formalization Notes` for the column-index range
     and nonzero guard on line 176), and `Papers.arxiv_2406_16413.IsValidStateTuple`
     ($\mathcal{T}_b$).
   - `Papers.arxiv_2406_16413.RowWord.Equiv` ($w \equiv w'$ via $\sigma \in \mathfrak{S}_{\lceil
     b/2 \rceil}$), `Papers.arxiv_2406_16413.RowWord.IsCanonical`,
     `Papers.arxiv_2406_16413.RowWord.isCanonical_iff_isLeast_lex` (characterizing canonical
     restricted-growth representatives $[w]$ as the lexicographic minima of their
     $\equiv$-equivalence classes), `Papers.arxiv_2406_16413.RowWord.canonize`, and the quotient
     bijection `Papers.arxiv_2406_16413.automatonStateEquivQuotient` ($Q_b \simeq \mathcal{T}_b /
     {\equiv}$).
   - `Papers.arxiv_2406_16413.AutomatonState b` ($Q_b$),
     `Papers.arxiv_2406_16413.AutomatonState.initial b` ($q_{0,b} = (0^b, \mathbf{F},
     \mathbf{F})$), and `Papers.arxiv_2406_16413.AutomatonState.IsAccepting` ($F_b$).
3. **Partial transition function $\delta_b$, automaton $\mathcal{A}_b$, Example 1, and Figure 1
   (Section 2, lines 213–337)**:
   - `Papers.arxiv_2406_16413.CanTransition` (the no-lost-component domain guard: for every
     $a \in \{1, \dots, \lceil b/2 \rceil\}$, $|\mathrm{Pos}_a(w)| > 0 \implies \mathrm{Pos}_a(w)
     \cap \mathrm{Pos}_1(u) \neq \emptyset$).
   - `Papers.arxiv_2406_16413.verticalWord` (*Vertical connexity* intermediate word $x$),
     `Papers.arxiv_2406_16413.NextRowStep`, `Papers.arxiv_2406_16413.NextRowRel`, and
     `Papers.arxiv_2406_16413.nextRowWord` (*Horizontal connexity* transitive closure of
     run-linking and left-to-right assignment of labels in $\{1, \dots, \lceil b/2 \rceil\}$).
   - `Papers.arxiv_2406_16413.transitionPartial` ($\delta_b: Q_b \times \Sigma_b \rightharpoonup
     Q_b$) and `Papers.arxiv_2406_16413.polyominoDFA b` ($\mathcal{A}_b$ as a Mathlib `DFA`).
   - `Papers.arxiv_2406_16413.example1_vertical_and_nextRowWord`,
     `Papers.arxiv_2406_16413.figure1_accepted`, and
     `Papers.arxiv_2406_16413.figure1_trace` verify Example 1 (width $b = 11$) and Figure 1
     (`\label{Ex_A5}`, width $b = 5$, height $h = 9$, including all ten visited states in
     Figure 1(c)).
4. **Theorem 1 — Bijection between recognized stacks and inscribed polyominoes (Section 2,
   lines 260–262)**:
   - `Papers.arxiv_2406_16413.PrefixInvariant`,
     `Papers.arxiv_2406_16413.eval_polyominoDFA_eq_some_implies_prefixInvariant`, and
     `Papers.arxiv_2406_16413.exists_eval_polyominoDFA_of_isPolyomino` establish the exact loop
     invariant connecting `(polyominoDFA b).eval S` to connected components and side-touching of
     `polyominoOfStack S`.
   - `Papers.arxiv_2406_16413.mem_accepts_polyominoDFA_iff_isInscribedPolyomino`,
     `Papers.arxiv_2406_16413.acceptedStackEquivInscribedPolyomino` (`AcceptedStack b h ≃
     InscribedPolyomino b h`), and
     `Papers.arxiv_2406_16413.card_inscribedPolyomino_eq_card_acceptedStack` prove Theorem 1 for
     all $b, h \in \mathbb{N}$.
5. **Exact state-count formula (Equation (1)) and Figure 2 table (Section 3, lines 350–369)**:
   - `Papers.arxiv_2406_16413.binaryRunsOfOnes` ($f(k)$, OEIS A069010) and
     `Papers.arxiv_2406_16413.canonicalWordsWithSupportEquivNCP` (bijection with
     `TauCeti.NoncrossingPartition` on the maximal $1$-runs of a binary support word $u$).
   - `Papers.arxiv_2406_16413.card_automatonState_eq` proves Equation (1),
     $$
       |Q_b| = 1 + \sum_{k=1}^{2^b - 1} C_{f(k)} \cdot 2^{\llbracket k \equiv 0 \bmod 2 \rrbracket}
         \cdot 2^{\llbracket k < 2^{b-1} \rrbracket},
     $$
     for all $b \in \mathbb{N}$,
     `Papers.arxiv_2406_16413.card_automatonState_figure2_table` verifies all twelve values in
     Figure 2 for $b = 0, 1, \dots, 11$
     (`1, 2, 6, 16, 40, 99, 247, 625, 1605, 4178, 11006, 29292`), and
     `Papers.arxiv_2406_16413.card_literalBoundedAutomatonState_seven` proves that the literal
     $\lceil b/2 \rceil$-bounded *Non-crossing* wording gives $626 \neq 625$ states at $b = 7$.
6. **Transfer matrix, general linear recurrence, rationality of $G_b$, and width $b = 2$
   generating function $G_2$ (Section 1, lines 126–134, and Section 3, lines 346–350)**:
   - `Papers.arxiv_2406_16413.transferMatrix`,
     `Papers.arxiv_2406_16413.card_inscribedPolyomino_eq_sum_transferMatrix_pow`,
     `Papers.arxiv_2406_16413.inscribedPolyomino_isSolution_linearRecurrence`,
     `Papers.arxiv_2406_16413.isUnit_transferDenomPoly`,
     `Papers.arxiv_2406_16413.inscribedPolyominoSeries_rational`, and
     `Papers.arxiv_2406_16413.inscribedPolyominoGenFun_rational` prove via the Cayley–Hamilton
     theorem that for every fixed width $b \in \mathbb{N}$, the sequence $h \mapsto
     |\mathrm{InscribedPolyomino}(b, h)|$ satisfies an explicit homogeneous linear recurrence of
     order $|Q_b|$ over $\mathbb{Z}$ and has a rational generating series
     `inscribedPolyominoGenFun b` ($G_b(x) = 1 + \sum_{h \ge 1} a_b(h)\,x^h \in
     \mathbb{Z}\llbracket X \rrbracket$) with unit denominator `transferDenomPoly b`.
   - `Papers.arxiv_2406_16413.inscribedPolyomino_widthTwo_recurrence`,
     `Papers.arxiv_2406_16413.isUnit_widthTwo_denom`, and
     `Papers.arxiv_2406_16413.inscribedPolyomino_widthTwo_genFun` prove the order-$3$ recurrence
     $a_2(h + 3) = 3 a_2(h + 2) - a_2(h + 1) - a_2(h)$ ($h \ge 1$) and the exact rational
     generating-function identity
     $G_2(x) = (2x^3 + 3x^2 - 2x + 1) / ((x - 1)(x^2 + 2x - 1))$
     (OEIS A034182). (In Section 3, line 346, Marin remarks that the explicit rational expressions
     for $G_3, G_4, G_5, G_6$ of degrees $9, 20, 49, 112$ are omitted from the compiled paper due
     to their size; the general rationality theorems `inscribedPolyominoSeries_rational` and
     `inscribedPolyominoGenFun_rational` apply to all $b \in \mathbb{N}$.)

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2406.16413v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 126–134): Linear recurrence for fixed $b$, generating function $G_b$, and exact formula for $G_2$ (OEIS A034182) | `Papers/arxiv_2406_16413/GeneratingFunction.lean` | `Papers.arxiv_2406_16413.transferMatrix`, `Papers.arxiv_2406_16413.inscribedPolyomino_isSolution_linearRecurrence`, `Papers.arxiv_2406_16413.inscribedPolyominoGenFun`, `Papers.arxiv_2406_16413.isUnit_transferDenomPoly`, `Papers.arxiv_2406_16413.inscribedPolyominoGenFun_rational`, `Papers.arxiv_2406_16413.inscribedPolyomino_widthTwo_recurrence`, `Papers.arxiv_2406_16413.isUnit_widthTwo_denom`, `Papers.arxiv_2406_16413.inscribedPolyomino_widthTwo_genFun` |
| Section 2 (lines 144–212): Inscribed polyominoes, $\Sigma_b$, state triplets $\mathcal{T}_b$, equivalence $\equiv$, canonical representative $[w]$, state set $Q_b$, initial state $q_{0,b}$, accepting states $F_b$ | `Papers/arxiv_2406_16413/StateSpace.lean` | `Papers.arxiv_2406_16413.IsInscribedPolyomino`, `Papers.arxiv_2406_16413.PolyominoRow`, `Papers.arxiv_2406_16413.IsValidStateTuple`, `Papers.arxiv_2406_16413.RowWord.Equiv`, `Papers.arxiv_2406_16413.RowWord.isCanonical_iff_isLeast_lex`, `Papers.arxiv_2406_16413.AutomatonState`, `Papers.arxiv_2406_16413.automatonStateEquivQuotient` |
| Section 2 (lines 213–258, 264–337): Transition function $\delta_b$, *Vertical connexity*, *Horizontal connexity*, *Adjacency*, automaton $\mathcal{A}_b$, Example 1, Figure 1 | `Papers/arxiv_2406_16413/Transition.lean` | `Papers.arxiv_2406_16413.CanTransition`, `Papers.arxiv_2406_16413.verticalWord`, `Papers.arxiv_2406_16413.nextRowWord`, `Papers.arxiv_2406_16413.transitionPartial`, `Papers.arxiv_2406_16413.polyominoDFA`, `Papers.arxiv_2406_16413.example1_vertical_and_nextRowWord`, `Papers.arxiv_2406_16413.figure1_accepted`, `Papers.arxiv_2406_16413.figure1_trace` |
| Section 2, Theorem 1 (lines 260–262): Bijection between stacks of size $h$ recognized by $\mathcal{A}_b$ and polyominoes inscribed in a $b \times h$ rectangle | `Papers/arxiv_2406_16413/Bijection.lean` | `Papers.arxiv_2406_16413.PrefixInvariant`, `Papers.arxiv_2406_16413.mem_accepts_polyominoDFA_iff_isInscribedPolyomino`, `Papers.arxiv_2406_16413.acceptedStackEquivInscribedPolyomino`, `Papers.arxiv_2406_16413.card_inscribedPolyomino_eq_card_acceptedStack` |
| Section 3, Equation (1) and Figure 2 (lines 350–369): Exact formula for $|Q_b|$ via Catalan numbers $C_{f(k)}$ and OEIS A069010 run count $f(k)$, table for $b = 0, \dots, 11$ | `Papers/arxiv_2406_16413/StateCount.lean` | `Papers.arxiv_2406_16413.binaryRunsOfOnes`, `Papers.arxiv_2406_16413.canonicalWordsWithSupportEquivNCP`, `Papers.arxiv_2406_16413.stateCountFormula`, `Papers.arxiv_2406_16413.card_automatonState_eq`, `Papers.arxiv_2406_16413.card_automatonState_figure2_table`, `Papers.arxiv_2406_16413.card_literalBoundedAutomatonState_seven` |
