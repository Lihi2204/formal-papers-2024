# Geochromatic Number when Crossings are Independent (`arXiv:2403.16088`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debra L. Boutin and Alice Dean, *"Geochromatic Number when Crossings are Independent"* (`arXiv:2403.16088`, submitted `2024-03-24`, `GeochromIndep.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_16088`.

## Formalization Notes

Notes on discrepancies encountered when formalizing `GeochromIndep.tex` (`arXiv:2403.16088`, submitted `2024-03-24`).

### 1. Theorem 7 (`GeochromIndep.tex:576`) and Figure `fig:NewThm` (`GeochromIndep.tex:510-585`)

- **Statement & Construction in Source**: For $n \in \mathbb{Z}^+$ and $m = n + 1$, the proof constructs a $3m$-vertex convex geometric graph (`fig:NewThm`, vertices labeled $1, \dots, 3m$ around the convex hull) consisting of the triangle $(v_1, v_{m+1}, v_{2m+1})$ together with $m - 1$ length-2 paths $v_{m+i} - v_i - v_{2m+i}$ for $2 \le i \le m$ (line 582 writes $3 \le i \le m - 1$ by an index typo that would omit $i = m$, while Figure `fig:NewThm` and line 584's $3m - (m - 1)$ count include all $m - 1$ paths), and claims $X(\overline{G}) = 3m$ and $X'(\overline{G}) = 3m - (m - 1) = 2m + 1$, giving $X(\overline{G}) - X'(\overline{G}) = n$.
- **Note**: While the statement of Theorem 7 ($\forall n \in \mathbb{Z}^+, \exists \overline{G},\ X(\overline{G}) - X'(\overline{G}) = n$) is true, the `fig:NewThm` family does not satisfy $X(\overline{G}) = 3m$ for $m \ge 3$ ($n \ge 2$). At $m = 3$ ($n = 2$), the $9$-vertex graph (`figNewThm 3`, with $0$-based vertices $0, \dots, 8$) has edges $\{0, 3\}, \{3, 6\}, \{0, 6\}, \{1, 4\}, \{1, 7\}, \{2, 5\}, \{2, 8\}$. Neither $\{2, 5\}$ ($v_3 v_6$) nor $\{1, 7\}$ ($v_2 v_8$) crosses the other (their endpoints satisfy $1 < 2 < 5 < 7$, so they are nested rather than interleaved). Mapping $0, 1, 2, 3, 4, 6, 8$ to $0, 1, 2, 3, 4, 6, 7$ and identifying $5$ and $7$ ($v_6$ and $v_8$) at vertex $5$ of the non-convex planar $8$-clique
  $$p_0 = (0,0),\ p_1 = (4,-20),\ p_2 = (12,-20),\ p_3 = (20,0),\ p_4 = (18,30),\ p_5 = (11,40),\ p_6 = (10,20),\ p_7 = (2,30)$$
  yields a valid geometric homomorphism $\text{figNewThm } 3 \to \overline{K}_8$. Consequently, $X(\text{figNewThm } 3) \le 8 < 9$, whereas $X'(\text{figNewThm } 3) = 7$ (the vertices $\{0, 1, 2, 3, 4, 5, 6\}$ are pairwise adjacent or in crossing edges), so $X(\text{figNewThm } 3) - X'(\text{figNewThm } 3) \le 1 \ne 2$. (Line 582 also contains minor index typos, writing $\{1, m+2\}$, $\{m+1, 2m+2\}$, and $g(v_{m+1}), g(v_{2m+1})$ in place of $\{v_1, v_{m+1}\}$, $\{v_{m+1}, v_{2m+1}\}$, and $g(v_{m+2}), g(v_{2m+2})$.)
- **Formalization & Counterexample**:
  - `figNewThm`, `figNewThm_three_pseudoGeochromaticNumber`, and `figNewThm_three_geochromaticNumber_le_eight` in `Papers/arxiv_2403_16088/PseudoGeochromatic.lean` formally verify $X'(\text{figNewThm } 3) = 7$ and $X(\text{figNewThm } 3) \le 8$.
  - `gapWitnessGraph`, `gapWitnessGraph_pseudoGeochromaticNumber`, `gapWitnessGraph_geochromaticNumber`, and `exists_geochromaticNumber_sub_pseudoGeochromaticNumber_eq` in `Papers/arxiv_2403_16088/PseudoGeochromatic.lean` repair Theorem 7 by using a base convex $4$-clique $\{0, n+1, 2n+2, 3n+3\}$ together with $n$ cyclically interleaved copies of $K_4 - \{x_k, y_k\}$ on $\{k, (n+1)+k, 2(n+1)+k, 3(n+1)+k\}$ ($1 \le k \le n$). In this $(4n + 4)$-vertex convex graph, only the pairs $\{x_k, y_k\}$ can share a pseudo-geochromatic color ($X'(\overline{G}) = 3n + 4$), while each path $x_k - z_k - y_k$ crosses all three edges of the triangle $\{0, n+1, 2n+2\}$ so $g(x_k) \ne g(y_k)$ under any geometric homomorphism ($X(\overline{G}) = 4n + 4$), giving $X(\overline{G}) - X'(\overline{G}) = n$ for every $n \in \mathbb{N}$.

### 2. Proof Exposition Note in Theorem 6 (`GeochromIndep.tex:470`)

- **Statement & Proof in Source**: Theorem 6 (`thm:2n3`, $X(\overline{G}) \le 2\chi(G)$ when $\chi(G) \in \{2, 3\}$ and crossings are independent) is true as stated. In the $\chi(G) = 3$ proof at `GeochromIndep.tex:470`, where $K_3$ embeds on $\{1, 3, 5\}$ inside the convex $6$-clique $\overline{K}_6$ ($1 < 2 < 3 < 4 < 5 < 6$), the text considers incident edge images $\alpha(e_1) = \{1, 3\}$ and $\alpha(e_2) = \{3, 5\}$ with $\alpha(u) = 1$, $\alpha(v) = \alpha(x) = 3$, $\alpha(y) = 5$, modifies $\beta(x) = \alpha(x) + 1 = 4$, and writes $\beta(e_2) = \{2, 5\}$ (which conflates two cases: modifying $\beta(x) = 4$ gives $\{4, 5\}$, which does not cross $\{1, 3\}$ since $1 < 3 < 4 < 5$, whereas $\{2, 5\}$ arises from shared color $1$). Incrementing the shared color on the appropriate incident edge resolves all three shared-color cases in $\overline{K}_6$:
  - shared color $3$ ($\{1, 3\}$ and $\{3, 5\}$): increment $3 \mapsto 4$ on $e_1$ to obtain $\{1, 4\}$ and $\{3, 5\}$ ($1 < 3 < 4 < 5$, interleaved);
  - shared color $1$ ($\{1, 3\}$ and $\{1, 5\}$): increment $1 \mapsto 2$ on $e_2$ to obtain $\{1, 3\}$ and $\{2, 5\}$ ($1 < 2 < 3 < 5$, interleaved);
  - shared color $5$ ($\{1, 5\}$ and $\{3, 5\}$): increment $5 \mapsto 6$ on $e_2$ to obtain $\{1, 5\}$ and $\{3, 6\}$ ($1 < 3 < 5 < 6$, interleaved).
- **Formalization**: `geochromaticNumber_le_two_mul_chromaticNumber_of_eq_two_or_three` (`doubleRule`) in `Papers/arxiv_2403_16088/IndependentCrossings.lean` proves Theorem 6 across all shared-vertex and identical-edge colorings.

## Source & Attribution

- **Title**: *Geochromatic Number when Crossings are Independent*
- **Author(s)**: Debra L. Boutin, Alice Dean
- **Copyright**: Copyright © 2024 Debra L. Boutin, Alice Dean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16088 (`arXiv:2403.16088v1`, submitted `2024-03-24`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- Every definition, lemma, and theorem in `GeochromIndep.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without extra axioms or `sorry`.
- In `Defs.lean` (`geochromaticNumber_eq_zero_iff`), `geochromaticNumber` is valued in `ℕ∞` and equals `0` iff the vertex type is empty (matching Mathlib's `SimpleGraph.chromaticNumber`), while for every nonempty geometric graph it equals the least positive integer $n$ admitting a geometric homomorphism to a geometric $n$-clique.
- Theorems 3–6 (`IndependentCrossings.lean`) hold for arbitrary vertex types `V : Type*` without finiteness assumptions; when `Gbar.graph.chromaticNumber = ⊤`, the upper bounds hold trivially in `ℕ∞`.
- For Theorem 7 (`GeochromIndep.tex:576`), the construction in `fig:NewThm` fails at $m = 3$ ($n = 2$), where $X'(\overline{G}) = 7$ while $X(\overline{G}) \le 8 < 9$. Both the compiling counterexample on `figNewThm 3` and a repaired infinite family `gapWitnessGraph n` on `4n + 4` vertices satisfying $X'(\overline{G}) = 3n + 4$ and $X(\overline{G}) = 4n + 4$ for all $n \in \mathbb{N}$ are formalized in `PseudoGeochromatic.lean` (see `## Formalization Notes`).

## Module Map & Source Correspondence

| Module | Contents | Source (`GeochromIndep.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_16088.lean` | Public barrel importing all submodules | — |
| `Papers/arxiv_2403_16088/Defs.lean` | `GeometricGraph`, `EdgesCross`, `IsCrossing`, `crossingEdist`, `AllCrossingsDistAtLeast`, `HasIndependentCrossings`, `GeoHom`, `GeometricIso`, `GeoColorable`, `geochromaticNumber`, `IsPseudoGeoColoring`, `PseudoGeoColorable`, `pseudoGeochromaticNumber` | Lines 92–100, 216–217 (Def. 1), 244–247 (Defs. 2–3), 477 |
| `Papers/arxiv_2403_16088/ConvexChords.lean` | `convexClique`, `no_crossing_of_nonconvex_four` (`lem:nonconvex`), `convex_openSegment_inter_iff`, `convex_edgesCross_iff` (`lem:convex`), `convexClique_edgesCross_iff_isInterleaved` | Lines 233–239 (Lemmas 1–2) |
| `Papers/arxiv_2403_16088/Obstructions.lean` | `planarK4`, `planarClique`, Theorem 1 (`thm:obs` parts (a)–(d)), $X \ge 4$ with crossings, $X \in \{1, 2, 3\}$ characterizations, `crossingCount`, Theorem 2 (`exists_crossingCount_eq_and_geochromaticNumber_eq_four`) | Lines 174–178 (Thm. 1), 221–225, 227–229 (Thm. 2) |
| `Papers/arxiv_2403_16088/IndependentCrossings.lean` | Theorem 3 (`thm:dist2`), Theorem 4 (`thm:chinX2n`), Theorem 5 (`thm:chinX3n`), Theorem 6 (`thm:2n3`) | Lines 287–289 (Thm. 3), 417–418 (Thm. 4), 443–444 (Thm. 5), 461 (Thm. 6) |
| `Papers/arxiv_2403_16088/PseudoGeochromatic.lean` | `figDiffColor` ($X' = 5 < 6 = X$), amended Theorem 7 (`gapWitnessGraph`, $X' = 3n + 4$, $X = 4n + 4$, $X - X' = n$), `figNewThm 3` counterexample ($X' = 7$, $X \le 8$) | Lines 477–504 (`fig:diffcolor`), 510–585 (`fig:NewThm`, Thm. 7) |
