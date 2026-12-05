# Formalization of *On Mixed Cages of Girth 6* (`arXiv:2401.14768v3`)

Lean 4 formalization of Gabriela Araujo-Pardo and Mirabel Mendoza-Cadena,
*On Mixed Cages of Girth 6* (`arXiv:2401.14768v3`, https://arxiv.org/abs/2401.14768).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (Conjecture 1, `BehzadChartrandWallConjecture`, is defined as an explicit `Prop` predicate; Conjecture 8 is omitted as a conditional theorem because it relies on the refuted Theorem 7).

## Scope

All formalized definitions, constructions, theorems, lemmas, corollaries, and refutations in
`Papers.arxiv_2401_14768` are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Sections 1–3 & 5 (all sound results formalized in full)**:
  - Section 1–2 definitions, the Behzad–Chartrand–Wall conjecture (Conjecture 1, as a `Prop`
    definition), and **Theorem 2** (the AHM lower bound, proved unconditionally for all $z \ge 1$
    and $g \ge 3$).
  - Section 3 **Lemma 3**, **Theorem 4**, **Corollary 5**, and **Corollary 6**: the bipartite
    circulant mixed graphs $C_m, C_x$, the infinite girth-$6$ family $G_{p, q}$ of order $4q^2$
    for prime $q \ge 3$ (both odd and even $p = (q - 1)/2$), and the upper bound
    $n[\lceil p/2 \rceil, q; 6] \le 4q^2$.
  - Section 5 **Theorem 9**: explicit nine-step derivation of the $30$-vertex `[1, 3; 6]`-mixed
    cage from the projective plane incidence graph $G_{(2, 4)}$ over $\mathbb{F}_4$
    (`GaloisField 2 2`), establishing $n[1, 3; 6] = 30$.
- **Section 4 (refuted key result)**: **Theorem 7** (`thm:lower_bound_mixedCages`,
  `arxiv-OnMixedCages.tex:429-431`) is **not valid under the stated hypotheses** and is formally
  disproved under standard Lean axioms via concrete counterexamples at `(z, r, g) = (2, 1, 4)`
  and `(4, 2, 4)`. Its dependent downstream statement **Conjecture 8**
  (`conj:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:438-440`) is omitted as a conditional
  theorem, and its concrete instances at `(2, 1, 4)` and `(4, 2, 4)` are refuted unconditionally.
  See [Refuted Key Results](#refuted-key-results) and `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2401_14768.lean`: Top-level umbrella re-exporting all five modules.
- `Papers/arxiv_2401_14768/Defs.lean`: Core definitions (`IsDigraphParam`, `HasDigraphParamOfOrder`,
  `digraphCageOrder`, `circulantDigraph`, `BehzadChartrandWallConjecture`, `ahmBound`,
  `biaffineGraph`, `projPlaneGraph`, `projPlaneGraphIso`, `biaffineGraphIsoInduceProjPlane`)
  built on the canonical `MixedGraph`, `MixedGraph.IsMixedRegular`,
  `MixedGraph.IsMixedRegularOfGirth`, `MixedGraph.mixedCageOrder`, `MixedGraph.IsMixedCage`,
  `Digraph`, `Digraph.IsRegularOfDegree`, `Digraph.egirth`, and `SimpleGraph.mooreBoundOdd`
  carriers.
- `Papers/arxiv_2401_14768/AHMBound.lean`: Proof of Section 2, Theorem 2 (`ahm_lower_bound`,
  `ahm_lower_bound_general`, `card_ge_ahmBound`, `card_ge_ahmBound_of_isMixedRegularOfGirth`) via
  pairwise disjoint Moore balls attached along a directed path of length $g - 1$.
- `Papers/arxiv_2401_14768/BiaffineFamily.lean`: Section 3 construction and regularity/girth
  analysis of `bipartiteJumpMixedGraph`, `lineDigraphC` ($C_m$), `pointDigraphC` ($C_x$), the
  biaffine graph $B_q$, and $G_{p, q}$ (`Gpq`), proving Lemma 3
  (`lemma_digraph_Cm_is_mixed_graph`, `lemma_digraph_Cx_is_mixed_graph`), Theorem 4
  (`theorem_family_is_mixed_graph_odd`), Corollary 5 (`corollary_family_is_mixed_graph_even`), and
  Corollary 6 (`corollary_mixedCageOrder_le_four_mul_sq_odd`,
  `corollary_mixedCageOrder_le_four_mul_sq_even`).
- `Papers/arxiv_2401_14768/LowerBoundRefutation.lean`: Standard-Lean-axioms disproof of Theorem 7
  at `(2, 1, 4)` (`counterexample214`, order $8 < 7 + 6 - 4 = 9$) and `(4, 2, 4)`
  (`counterexample424`, order $16 < 13 + 8 - 4 = 17$), unconditional proofs of
  `digraphCageOrder 2 4 = 7` and `digraphCageOrder 4 4 = 13`, standing-hypothesis non-vacuity,
  and instance-level refutation of Conjecture 8.
- `Papers/arxiv_2401_14768/Cage136.lean`: Section 5, Theorem 9 — nine-step derivation of
  `cage136` from `projPlaneGraph K` (for any `4`-element field `K`, instantiated on Mathlib's
  `GaloisField 2 2` via `exists_primitive_galoisField_2_2` and
  `theorem_cage136_derived_from_galoisField_2_2`), `[1, 3]`-mixed regularity
  (`isMixedRegular_cage136`), mixed girth $6$ (`isMixedRegularOfGirth_cage136`),
  `MixedGraph.mixedCageOrder 1 3 6 = 30` (`mixedCageOrder_one_three_six`), and
  `theorem_cage136_derived_from_projPlaneGraph` / `isMixedCage_cage136`.

## Refuted Key Results

- **Theorem 7** (`thm:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:429-431`,
  `arXiv:2401.14768v3`): Refuted under standard Lean axioms by
  `Papers.arxiv_2401_14768.disproof_theorem_lower_bound_mixedCages` (at `(z, r, g) = (2, 1, 4)`
  with `1 ≤ z`, `1 ≤ r`, `3 ≤ g`) and
  `Papers.arxiv_2401_14768.disproof_theorem_lower_bound_mixedCages_ge_two` (at
  `(z, r, g) = (4, 2, 4)` with `2 ≤ z`, `2 ≤ r`, `4 ≤ g`), paired with the standing-hypothesis
  non-vacuity witness `Papers.arxiv_2401_14768.nonvacuity_standing_hypotheses_lower_bound`.
  Detailed analysis and counterexample verification are recorded in `## Formalization Notes`.
- **Instance-level refutation of Conjecture 8** (`conj:lower_bound_mixedCages`,
  `arxiv-OnMixedCages.tex:438-440`, `arXiv:2401.14768v3`):
  `Papers.arxiv_2401_14768.disproof_conjecture_lower_bound_mixedCages_instance` proves
  unconditionally that at both `(2, 1, 4)` and `(4, 2, 4)` the Behzad–Chartrand–Wall equality
  $n[z, g] = z(g - 1) + 1$ holds while the conjectured bound fails.

Downstream results not formalized (depend on refuted `thm:lower_bound_mixedCages`): Conjecture 8
(`conj:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:438-440`).

## Formalization Notes

- In Section 2 (`arxiv-OnMixedCages.tex:156`), the recalled odd-girth Moore bound display formula
  writes the lower summation limit as `i = 1` instead of `i = 0`, whereas the tree construction
  (`arxiv-OnMixedCages.tex:161-162`) and all concrete evaluations in the paper
  ($n_{\mathrm{AHM}}[1, 3; 6] = 30$ in Section 4/5 and $n_{\mathrm{AHM}}[1, 5; 6] = 66$ in Figure 3,
  `arxiv-OnMixedCages.tex:424`) use the standard odd-girth Moore bound `SimpleGraph.mooreBoundOdd`
  (summation starting at `i = 0`). The formalization uses `SimpleGraph.mooreBoundOdd` throughout.
- In Section 3, Corollary 6 (`arxiv-OnMixedCages.tex:287-289`), the concluding inequality prints
  `$n[z, r; g] \le 4q^2$` as a typographical placeholder for `$n[\frac{p+1}{2}, q; 6] \le 4q^2$`
  introduced in the preceding sentence. `corollary_mixedCageOrder_le_four_mul_sq_odd` formalizes
  the intended bound $n[(p+1)/2, q; 6] \le 4q^2$ (and `corollary_mixedCageOrder_le_four_mul_sq_even`
  gives the even-$p$ counterpart from Corollary 5).
- In Section 5, Step 4 (`arxiv-OnMixedCages.tex:466`), `$L_\alpha^2$` denotes the line class
  $L_{\alpha^2}$ as shown in Figure 4 (`arxiv-OnMixedCages.tex:491`), and Step 2
  (`arxiv-OnMixedCages.tex:461`) prints `[\alpha^2\alpha]` for `[\alpha^2, \alpha]` (`l-3-2` in
  Figure 4).
- In Section 2, Conjecture 1 (`conj:order_of_digraph_is_verticesCirculant`,
  `arxiv-OnMixedCages.tex:147-149`) is formalized as the named `Prop` definition
  `Papers.arxiv_2401_14768.BehzadChartrandWallConjecture`.

### 1. Theorem 7 (`thm:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:429-431`, `arXiv:2401.14768v3`)

#### Compiled statement

Section 4 (`arxiv-OnMixedCages.tex:429-431`) states:

> **Theorem 7.** Let $n[z,r;g]$ be the minimum order of a $[z,r;g]$-mixed cage. Then,
> $n[z,r;g] \ge n[z,g] + n_{\mathrm{AHM}}[1,r;g] - g$.

The proof (`arxiv-OnMixedCages.tex:432-434`) argues that a $[z,r;g]$-mixed graph must contain at
least $n[z,g]$ vertices from its $z$-regular directed subgraph of girth at least $g$, and then adds
the mixed tree $\mathcal{T}_{r,g}$ on $g$ consecutive vertices, contributing an additional
$n_{\mathrm{AHM}}[1,r;g] - g$ vertices.

#### Mathematical obstruction

The vertex set of the Moore-tree attachment $\mathcal{T}_{r,g}$ on $g$ consecutive vertices of a
directed cycle does not need to be disjoint from the remaining $n[z,g] - g$ vertices of the
$z$-regular arc subgraph. Consequently, the two lower bounds $n[z,r;g] \ge n[z,g]$ and
$n[z,r;g] \ge n_{\mathrm{AHM}}[1,r;g]$ hold individually, but their sum minus $g$ is not a valid
lower bound on $n[z,r;g]$.

#### Counterexamples and Lean disproofs

Two concrete finite counterexamples on `MixedGraph` and `Digraph` are proved unconditionally under
standard Lean axioms in `Papers/arxiv_2401_14768/LowerBoundRefutation.lean`:

1. **Parameters $(z, r, g) = (2, 1, 4)$**:
   - The $8$-vertex mixed graph `Papers.arxiv_2401_14768.counterexample214` on
     `ZMod 4 × Fin 2` (wreath product of a directed $4$-cycle with $K_2$ fibers: undirected edge
     within each fiber `(i, 0) ~ (i, 1)`, and directed arcs `(i, a) → (i + 1, b)` for all
     `a, b : Fin 2`) is a `[2, 1; 4]`-mixed graph (`isMixedRegularOfGirth_counterexample214`), so
     $n[2, 1; 4] \le 8$ (`mixedCageOrder_two_one_four_le`).
   - Every $2$-regular loopless digraph of girth $4$ has at least $7$ vertices and
     $\vec{C}_7(1, 2)$ achieves order $7$, so $n[2, 4] = 7$ (`digraphCageOrder_two_four`).
   - Meanwhile $n_{\mathrm{AHM}}[1, 1; 4] = 6$ (`ahmBound_one_four`), giving
     $n[2, 4] + n_{\mathrm{AHM}}[1, 1; 4] - 4 = 7 + 6 - 4 = 9 > 8 \ge n[2, 1; 4]$.
2. **Parameters $(z, r, g) = (4, 2, 4)$** (satisfying $z \ge 2$, $r \ge 2$, $g \ge 4$):
   - The $16$-vertex mixed graph `Papers.arxiv_2401_14768.counterexample424` on
     `ZMod 4 × ZMod 4` (undirected $4$-cycles within each fiber `(i, a) ~ (i, a ± 1)`, and
     directed arcs `(i, a) → (i + 1, b)` for all `a, b : ZMod 4`) is a `[4, 2; 4]`-mixed graph
     (`isMixedRegularOfGirth_counterexample424`), so $n[4, 2; 4] \le 16$
     (`mixedCageOrder_four_two_four_le`).
   - Every $4$-regular loopless digraph of girth $4$ has at least $13$ vertices and
     $\vec{C}_{13}(1, 2, 3, 4)$ achieves order $13$, so $n[4, 4] = 13$
     (`digraphCageOrder_four_four`).
   - Meanwhile $n_{\mathrm{AHM}}[1, 2; 4] = 8$ (`ahmBound_two_four`), giving
     $n[4, 4] + n_{\mathrm{AHM}}[1, 2; 4] - 4 = 13 + 8 - 4 = 17 > 16 \ge n[4, 2; 4]$.

Public Lean theorems (all proved under standard Lean axioms):

- `Papers.arxiv_2401_14768.nonvacuity_standing_hypotheses_lower_bound`: witnesses that the
  standing hypotheses (existence of both `[z, r; g]`-mixed graphs and `z`-regular digraphs of
  girth `g`) are inhabited at `(2, 1, 4)` and `(4, 2, 4)`.
- `Papers.arxiv_2401_14768.disproof_theorem_lower_bound_mixedCages`: provides a formal
  counterexample to the universal claim of Theorem 7 under `1 ≤ z`, `1 ≤ r`, `3 ≤ g`, and
  existence of both graphs.
- `Papers.arxiv_2401_14768.disproof_theorem_lower_bound_mixedCages_ge_two`: formally disproves
  the same bound even under the stricter standing hypotheses `2 ≤ z`, `2 ≤ r`, `4 ≤ g`.

### 2. Dependent Downstream Result: Conjecture 8 (`conj:lower_bound_mixedCages`, `arxiv-OnMixedCages.tex:438-440`)

Section 4 (`arxiv-OnMixedCages.tex:438-440`) derives Conjecture 8 directly by substituting
Conjecture 1 (Behzad–Chartrand–Wall, $n[z, g] = z(g - 1) + 1$) into Theorem 7:

> **Conjecture 8.** If Conjecture 1 is true, then
> $n[z,r;g] \ge z(g-1) + 1 + n_{\mathrm{AHM}}[1,r;g] - g$.

Because Conjecture 8 relies directly on the refuted `thm:lower_bound_mixedCages`, it is not
formalized as a conditional implication in Lean. Moreover, at both `(z, r, g) = (2, 1, 4)` and
`(4, 2, 4)`, the
Behzad–Chartrand–Wall equality $n[z, g] = z(g - 1) + 1$ holds unconditionally while the conjectured
lower bound $z(g - 1) + 1 + n_{\mathrm{AHM}}[1, r; g] - g \le n[z, r; g]$ fails
(`Papers.arxiv_2401_14768.disproof_conjecture_lower_bound_mixedCages_instance`).

## Source & Attribution

- **Title**: *On Mixed Cages of Girth 6*
- **Author(s)**: Gabriela Araujo-Pardo, Mirabel Mendoza-Cadena
- **Copyright**: Copyright © 2026 Gabriela Araujo-Pardo, Mirabel Mendoza-Cadena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14768 (`arXiv:2401.14768v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) sections are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
