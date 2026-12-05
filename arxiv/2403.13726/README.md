# Rainbow Considerations Around the Hales-Jewett Theorem (`arXiv:2403.13726v1`)

Lean 4 formalization of Amanda Montejano, *"Rainbow considerations around the Hales-Jewett
theorem"*, `arXiv:2403.13726v1` (submitted 20 March 2024, `math.CO`), inside
`namespace Papers.arxiv_2403_13726`.

## Scope

Every original definition, construction, intermediate claim, example, and theorem of
`arXiv:2403.13726v1`, together with Theorem 1.1 (Hales–Jewett), the base-$t$ derivation of van der
Waerden's theorem, and the hypergraph anti-Ramsey carriers and bounds introduced in Section 3, is
formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no external axioms or unproved hypotheses:

- **Section 1**:
  - Geometric lines (`Combinatorics.IsGeometricLine`, `Combinatorics.geometricLines`) and
    combinatorial lines (`IsCombinatorialLine`, `combinatorialLines`) on the discrete cube
    $C_t^n = (\mathrm{Fin}\,n \to \mathrm{Fin}\,t)$.
  - Color classes (`colorClass`), balanced colorings (`IsBalancedColoring`), monochromatic and
    rainbow subsets (`IsMonochromatic`, `IsRainbow`), and rainbow-free colorings (`IsRainbowFree`).
  - Theorem 1.1: both the combinatorial and geometric Hales–Jewett theorems and least threshold
    numbers (`halesJewett_theorem`, `geometricHalesJewett_theorem`, `isLeast_halesJewettNumber`,
    `isLeast_geometricHalesJewettNumber`), together with the base-$t$ digit map
    $C_t^n \to [1, t^n]$ sending geometric and combinatorial lines to $t$-term arithmetic
    progressions and implying van der Waerden's theorem (`cubeToIcc`,
    `image_cubeToIcc_mem_arithProgs_of_isGeometricLine`, `vanDerWaerden_of_halesJewett`).
  - Complete resolution of Question 1.2 across all $t \ge 2$ and $n \ge 1$,
    including the positive cases $n = 1$, $t = 2$, and $(t, n) = (3, 2)$ and Theorem 1.3,
    which resolves all remaining $t \ge 3$, $n \ge 2$ with $(t, n) \ne (3, 2)$
    in the negative (`forall_balanced_exists_rainbow_geometricLine_iff`,
    `exists_balanced_rainbowFree_coloring_of_ne`).
  - Negative resolution of Question 1.4 via Theorem 1.5: for
    every even $t \ge 4$ and every $n$, there exists a balanced $(t / 2)^n$-coloring of $C_t^n$
    with no rainbow geometric or combinatorial lines
    (`exists_balanced_pow_div_two_rainbowFree_coloring`, `not_exists_uniform_rainbow_threshold`).
- **Section 2**:
  - Anti-Latin squares (`IsAntiLatinSquare`), equivalence with balanced rainbow-free $t$-colorings
    of $C_t^2$ (`isAntiLatinSquare_iff_isBalanced_and_isRainbowFree`), the $4 \times 4$ base
    square (`baseAntiLatin4`), and the recursive border extension (`extendAntiLatin`,
    `antiLatinSquare`) for all $t \ge 4$ (Example 2.1).
  - The Jungić et al. balanced rainbow-free $3$-coloring of $C_3^3$ (`jungicColoring`), exhaustive
    verification of $(t, n) = (3, 2)$ (`exists_rainbow_geometricLine_fin_three_dim_two`), and
    coordinate-projection lifting to $C_t^n$.
  - The recursive $(t / 2)^n$-coloring $g_n$ (`montejanoColoring`), the explicit tables for
    $C_6^1$ and $C_6^2$, Claim 1 (`card_colorClass_montejanoColoring`,
    `montejanoColoring_isBalanced`), and Claim 2 (`montejanoColoring_eq_zero_one_of_geometricLine`,
    `montejanoColoring_isRainbowFree`).
- **Section 3 and Background Literature Boundary**:
  - Hypergraph anti-Ramsey invariants `upperChromaticNumber` ($\overline{\chi}(H)$) and
    `balancedUpperChromatic` ($\overline{\chi}_b(H)$) on canonical `Hypergraph` carriers,
    equivalence with `(1, r - 1)`-constrained colorings on $r$-uniform hypergraphs, extremal
    characterization of $\overline{\chi}(H) + 1$, and divisibility $k \mid |V(H)|$ for balanced
    $k$-colorings.
  - Hypergraph models and bounds for geometric lines in $C_t^n$ (`geometricCubeHypergraph`,
    $(t / 2)^n \le \overline{\chi}_b(C_t^n) \le t^n - 1$), $m$-dimensional combinatorial subspaces
    in $C_t^n$ (`combinatorialSubspaceHypergraph`), and $t$-term arithmetic progressions in
    $[1, n]$ (`arithProgHypergraph`, balanced divisibility characterization `k ∣ n`, general
    $k < t, k \mid n$ lower bounds, and exact evaluation $\overline{\chi}_b(P_6^3) = 2$).
  - **External literature & open-problem boundary**: The open research directions posed in Problems
    1–4 of Section 3 (including the $\overline{\chi}_b(P_n^t) = \Theta(t^2)$ conjecture) are open
    problems, and the external prior-literature theorems on rainbow arithmetic progressions in
    $[1, n]$ surveyed for comparison in Section 1 (`main.tex:126`) and Section 3, Problem 3
    (`main.tex:278`) — due to Axenovich–Fon-Der-Flaass (2004), Conlon–Jungić–Radoičić (2007), and
    Jungić et al. (2003) — are outside the proved scope beyond the divisibility characterization,
    general $k < t, k \mid n$ lower bounds, $\overline{\chi}_b(P_6^3) = 2$, and the counterexamples
    to the unguarded congruence statements in `Errata.lean` (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_13726/Defs.lean` | Cube lines, colorings, Hales–Jewett thresholds (Theorem 1.1), and $n = 1$, $t = 2$ base cases |
| `Papers/arxiv_2403_13726/AntiLatinSquare.lean` | Anti-Latin square equivalence and recursive $t \times t$ construction ($t \ge 4$, Example 2.1) |
| `Papers/arxiv_2403_13726/BalancedColoringQ1.lean` | Jungić et al. $C_3^3$ coloring, $(3, 2)$ case analysis, and Theorem 1.3 (Question 1.2) |
| `Papers/arxiv_2403_13726/ExponentialColoring.lean` | Recursive $(t / 2)^n$-coloring (Theorem 1.5, Question 1.4) and Hales–Jewett $\Rightarrow$ van der Waerden |
| `Papers/arxiv_2403_13726/UpperChromatic.lean` | $\overline{\chi}(H)$, $\overline{\chi}_b(H)$, and cube / subspace hypergraph bounds |
| `Papers/arxiv_2403_13726/ArithProgHypergraph.lean` | Arithmetic-progression hypergraph $P_n^t$, divisibility characterization, and $\overline{\chi}_b(P_6^3) = 2$ |
| `Papers/arxiv_2403_13726/Errata.lean` | Formal counterexamples for literal inaccuracies in `arXiv:2403.13726v1` (see `## Formalization Notes`) |
| `Papers/arxiv_2403_13726.lean` | Top-level umbrella re-exporting all modules |

## Formalization Notes

The notes below record four minor typographical and divisibility inaccuracies in the compiled
source `main.tex` of Amanda Montejano, *"Rainbow considerations
around the Hales-Jewett theorem"* (`arXiv:2403.13726v1`, 2024-03-20), together with their
formal counterexamples in `Papers.arxiv_2403_13726.Errata` and amended formulations.

### 1. Decreasing Coordinate Formula in Geometric Lines (`main.tex`, line 89, Eq. (3))

- **Compiled statement**: In Section 1 (`main.tex:89`), the third coordinate option for a
  geometric line $\mathbf{x}_0, \dots, \mathbf{x}_{t-1}$ in $C_t^n$ over $[0, t - 1]$ is written
  as $x_{i, j} = n - i$ for every $0 \le i \le t - 1$, rather than $x_{i, j} = t - 1 - i$.
- **Why the literal formula fails**: Whenever $n + 1 \ne t$, no coordinate sequence
  $u : \mathrm{Fin}\,t \to \mathrm{Fin}\,t$ can satisfy $u(i) = n - i$ for all $0 \le i \le t - 1$:
  if $n \ge t$, then $u(0) = n \notin [0, t - 1]$; if $n \le t - 2$, then $n - (t - 1) < 0$. In
  particular, for $(t, n) = (4, 2)$, reading Eq. (3) literally omits the anti-diagonal of a
  $4 \times 4$ array and departs from the equivalence with anti-Latin squares in Section 2
  (`main.tex:146`).
- **Formal counterexample and repair**:
  - `Papers.arxiv_2403_13726.no_literal_cond3_of_ne_sub_one` and
    `Papers.arxiv_2403_13726.literal_geometricLine_fails_antiLatin_equiv` (`Errata.lean`).
  - `Combinatorics.IsGeometricLine` and `Papers.arxiv_2403_13726.isGeometricLine_iff_exists_seq`
    (`Defs.lean`) use the standard decreasing coordinate $x_{i, j} = t - 1 - i$.

### 2. Swapped Parameters in the Hales–Jewett Threshold (`main.tex`, line 97)

- **Compiled statement**: Theorem 1.1 (`main.tex:95–98`) introduces the least positive integer
  $HJ(t, k)$ for alphabet size $t$ and $k$ colors, and then writes *"for $n \ge HJ(k, t)$, every
  $k$-coloring of $C_t^n$ contains a monochromatic geometric (combinatorial) line"* with $t$ and
  $k$ transposed.
- **Why the literal bound fails**: At $(t, k, n) = (3, 2, 2)$, every $3$-coloring of $C_2^2$ has a
  monochromatic pair by the pigeonhole principle, so $HJ_{\mathrm{geom}}(2, 3) \le 2 = n$, whereas
  $C_3^2$ admits a $2$-coloring with no monochromatic geometric line.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2403_13726.geometricHalesJewettNumber_two_three_le_two`,
    `Papers.arxiv_2403_13726.exists_proper_two_coloring_three_two`, and
    `Papers.arxiv_2403_13726.swapped_hj_threshold_false_at_three_two` (`Errata.lean`).
  - `Papers.arxiv_2403_13726.halesJewett_theorem` and
    `Papers.arxiv_2403_13726.geometricHalesJewett_theorem` (`Defs.lean`) use the intended bound
    $n \ge HJ(t, k)$.

### 3. Border Counts in the Recursive Anti-Latin Square Construction (`main.tex`, line 164)

- **Compiled statement**: In Example 2.1 (`main.tex:148–165`), a
  $(t + 1) \times (t + 1)$ anti-Latin square is built from a $t \times t$ anti-Latin square $A_t$
  ($t \ge 4$) by adjoining a new left-hand column and a new bottom row using a new symbol $t + 1$
  times and each of the $t$ existing symbols once more, *"in such a way that the new symbol appear
  twice in the new column, twice in the new row, and twice in the right diagonal."*
- **Why the literal counts fail**: Every occurrence of the new symbol lies in the union of the new
  left-hand column and the new bottom row, so if it appears twice in each, it can appear at most
  $2 + 2 = 4 < t + 1$ times in total when $t \ge 4$. Moreover, the anti-diagonal $(r, t - r)$ meets
  the union of column $0$ and row $t$ only at the bottom-left corner $(t, 0)$, so the new symbol
  can appear at most once on the right diagonal.
- **Formal counterexample and repair**:
  - `Papers.arxiv_2403_13726.border_exact_two_impossible` and
    `Papers.arxiv_2403_13726.border_antiDiag_at_most_one_new_symbol` (`Errata.lean`).
  - `Papers.arxiv_2403_13726.extendAntiLatin` and
    `Papers.arxiv_2403_13726.isAntiLatinSquare_extendAntiLatin` (`AntiLatinSquare.lean`) place
    the shifted copy of $A_t$ in the upper-right $t \times t$ submatrix $(r, c + 1)$
    ($0 \le r, c < t$), place $1$ at $(t, 0)$, $0$ at $(t - 1, 0)$, and the new symbol $t$ in the
    top $t - 1$ cells $(0, 0), \dots, (t - 2, 0)$ of column $0$, and place $2, \dots, t - 1$ at
    $(t, 1), \dots, (t, t - 2)$ and the new symbol $t$ in the last $2$ cells $(t, t - 1), (t, t)$
    of row $t$ (giving $(t - 1) + 2 = t + 1$ occurrences of symbol $t$ and one additional
    occurrence of each symbol $0, \dots, t - 1$). Because the anti-diagonal of the upper-right
    $t \times t$ submatrix coincides with the anti-diagonal of $A_t$ and already contains strictly
    fewer than $t$ distinct symbols, adjoining $(t, 0)$ yields at most $t < t + 1$ distinct symbols
    on the anti-diagonal.

### 4. Divisibility and Order Hypotheses for $\overline{\chi}_b(P_n^t)$ (`main.tex`, line 278)

- **Compiled statement**: In Section 3, Problem 3 (`main.tex:277–278`), $P_n^t$ is defined on
  vertex set $[1, n]$ with $t$-term arithmetic progressions as edges, and earlier results of
  Axenovich–Fon-Der-Flaass and Jungić et al. are restated as: *"for every $n \equiv 0 \pmod{3}$,
  $\overline{\chi}_b(P_n^3) = 2$"* and *"for $t \ge 3$, and every $n \equiv 0 \pmod{t}$,
  $\lfloor t^2 / 4 \rfloor \le \overline{\chi}_b(P_n^t) \le \frac{t(t-1)^2}{2} - 1$."*
- **Why the unguarded congruence conditions fail**: By definition (`main.tex:107, 144, 261`), a
  balanced $k$-coloring partitions $[1, n]$ into $k$ nonempty color classes of equal size, which
  requires $k \mid n$; furthermore, whenever $k \ge t \ge 2$, each color class must have size at
  least $2$ ($n \ge 2k$), since color-class size $1$ ($n = k$) makes the coloring injective on
  $[1, t] \subseteq [1, n]$.
  1. When $n = 3m$ with $m$ odd, $2 \nmid n$, so $P_{3m}^3$ admits no balanced $2$-coloring and
     $\overline{\chi}_b(P_{3m}^3) \ne 2$ for every odd $m$ (in particular,
     $\overline{\chi}_b(P_3^3) = 1 \ne 2$).
  2. For every $t \ge 3$, taking $n = t$ satisfies $n \equiv 0 \pmod{t}$, yet every $t$-coloring of
     $[1, t]$ is injective on the progression $[1, t]$, giving
     $\overline{\chi}_b(P_t^t) \le t - 1 < \lfloor t^2 / 4 \rfloor$ for $t \ge 4$ (and
     $\overline{\chi}_b(P_3^3) = 1 < 2$, $\overline{\chi}_b(P_5^5) = 1 < 6$). Even for large
     $n \equiv 0 \pmod{t}$, $k \mid n$ alone does not suffice in general: in the cited works,
     balanced rainbow-free $4$-colorings of $[1, 4N]$ require $2 \mid N$ ($8 \mid n$), and Jungić
     et al.'s $\lfloor t^2 / 4 \rfloor$-coloring uses paired blocks under
     $2 \lfloor t^2 / 4 \rfloor \mid n$ (for $t = 3$, $6 \mid n$ gives $2 \mid n$, so
     $2 \le \overline{\chi}_b(P_n^3)$ for all even $n \ge 2$ and $\overline{\chi}_b(P_6^3) = 2$).
- **Formal counterexamples and proved results**:
  - `Papers.arxiv_2403_13726.not_isBalancedRainbowFreeColorable_arithProgHypergraph_two_of_odd`,
    `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_ne_two_of_odd`,
    `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_three_three`,
    `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_five_five`, and
    `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_self_lt_sq_div_four`
    (`Errata.lean`).
  - `Papers.arxiv_2403_13726.isBalancedKColoring_arithProgHypergraph_iff`,
    `Papers.arxiv_2403_13726.le_balancedUpperChromatic_arithProgHypergraph_of_lt_of_dvd`,
    `Papers.arxiv_2403_13726.two_le_balancedUpperChromatic_arithProgHypergraph_of_even`, and
    `Papers.arxiv_2403_13726.balancedUpperChromatic_arithProgHypergraph_six_three`
    (`ArithProgHypergraph.lean`).

## Source & Attribution

- **Title**: *Rainbow considerations around the Hales-Jewett theorem*
- **Author(s)**: Amanda Montejano
- **Copyright**: Copyright © 2024 Amanda Montejano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13726 (`arXiv:2403.13726`, version `arXiv:2403.13726v1`, 2024-03-20); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
