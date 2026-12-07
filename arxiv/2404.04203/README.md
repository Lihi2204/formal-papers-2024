# On a Generalization of Compact and Connected Spaces (`arXiv:2404.04203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nebojša Elez and Ognjen Papaz, *"On a generalization of compact and
connected spaces"*, `arXiv:2404.04203v1` (2024-04-05).

## Formalization Notes

**Paper**: Nebojša Elez and Ognjen Papaz, *"On a generalization of compact and connected spaces"*,
`arXiv:2404.04203v1` (2024-04-05), <https://arxiv.org/abs/2404.04203>.

During the Lean 4 formalization of `arXiv:2404.04203v1`, two minor statement discrepancies in the
compiled LaTeX source (`main.tex`) were identified and resolved with
machine-checked counterexamples and adjusted formulations.

---

### 1. Height Overlap in Example 3 (`arXiv:2404.04203v1`, `main.tex` lines 329–338)

#### Source statement

Example 3 (`main.tex` lines 330–333) defines, for every $n \in \mathbb{N}$ ($\mathbb{N} = \{1, 2, \dots\}$),
$$
A_n = \bigcup_{m \ge n + 1} \bigl([0, 1] \times \{1/n + 1/m\}\bigr), \qquad x_n = (1, 1/n),
$$
and sets
$$
X = \{x_n : n \in \mathbb{N}\} \cup \left(\bigcup_{n \in \mathbb{N}} A_n\right) \cup \{\mathbf{0}\},
$$
claiming that $X \subseteq \mathbb{R}^2$ is not a CCC space because any compact subspace
$K \subseteq X$ intersecting every connected component of $X$ must contain the infinite closed
discrete set $\{x_n : n \in \mathbb{N}\}$.

#### Discrepancy and counterexample

Under the lower summation bound $m \ge n + 1$, the horizontal segment heights $1/n + 1/m$ overlap
with the pole heights $1/k$ for every integer $k \ge 2$: setting $n = k + 1 \ge 1$ and
$m = k(k + 1) \ge (k + 1) + 1 = n + 1$ gives
$$
\frac{1}{k + 1} + \frac{1}{k(k + 1)} = \frac{k + 1}{k(k + 1)} = \frac{1}{k}.
$$
Consequently, for every $k \ge 2$, the entire horizontal segment $[0, 1] \times \{1/k\}$ lies in
$A_{k + 1} \subseteq X$, so $x_k = (1, 1/k)$ belongs to a connected horizontal segment meeting the
left boundary rather than forming a singleton connected component of $X$. The compact set
$$
K = \{(\min(y, 1), y) : y \in \{0, 1\} \cup \{1/n + 1/m : n \ge 1,\; m \ge n + 1\}\} \subseteq X
$$
then intersects every connected component of $X$, making the literal space $X$ a CCC space by
Theorem 2:

- **Module**: `Papers/arxiv_2404_04203/PlanarCounterexample.lean`
- **Literal definitions**: `Papers.arxiv_2404_04203.example3LiteralBand`,
  `Papers.arxiv_2404_04203.example3LiteralSet`
- **Identity & segment containment**:
  `Papers.arxiv_2404_04203.one_div_succ_add_one_div_mul_succ`,
  `Papers.arxiv_2404_04203.Icc_prod_singleton_one_div_subset_example3LiteralSet`
- **Refutation of the non-CCC claim on the literal formula**:
  `Papers.arxiv_2404_04203.isCCCSpace_example3LiteralSet : IsCCCSpace ↥example3LiteralSet`

#### Amended statement

Tightening the lower summation bound from $m \ge n + 1$ to $m \ge n^2 + 1$,
$$
A_n' = \bigcup_{m \ge n^2 + 1} \bigl([0, 1] \times \{1/n + 1/m\}\bigr),
$$
ensures $\frac{1}{n} + \frac{1}{m} \ne \frac{1}{k}$ for all $n \ge 1$, $m \ge n^2 + 1$, and
$k \ge 1$ (since $1/(n + 1) < 1/n + 1/m < 1/n$ for $n \ge 2$, and $1 < 1 + 1/m \le 3/2$ for
$n = 1$). Every step of the proof in Example 3 and the subsequent quasicomponent remark
(`main.tex` line 340) then holds verbatim:

- **Amended planar subspace (`ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`)**:
  `Papers.arxiv_2404_04203.planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.euclideanGCCNotCCCSet`
- **Height disjointness**: `Papers.arxiv_2404_04203.one_div_add_one_div_ne_one_div`
- **GCC, non-CCC, and quasicomponent theorems**:
  `Papers.arxiv_2404_04203.isGCCSpace_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.not_isCCCSpace_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.connectedComponent_eq_quasicomponent_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.exists_subspace_euclideanSpace_two_isGCCSpace_not_isCCCSpace`

---

### 2. Typographical Set-Difference Order in Corollary 2 (`arXiv:2404.04203v1`, `main.tex` line 376)

#### Source statement

The second sentence of Corollary 2 (`main.tex` line 376) reads:

> *"If $X$ is bounded subspace of $\mathbb{R}$ such that $X \setminus \mathbb{R}$ is locally
> connected then $X$ is a GCC space."*

#### Discrepancy and counterexample

For every subspace $X \subseteq \mathbb{R}$, the set difference $X \setminus \mathbb{R}$ is empty
and therefore vacuously locally connected. Taking the bounded subspace
$$
X = \bigcup_{n = 1}^{+\infty} \left(\frac{1}{n + 1}, \frac{1}{n}\right) \subseteq (0, 1) \subseteq \mathbb{R}
$$
gives a bounded subset with $X \setminus \mathbb{R} = \emptyset$ locally connected that is a
countable union of pairwise disjoint nonempty open intervals and hence is not a GCC space:

- **Module**: `Papers/arxiv_2404_04203/RealLine.lean`
- **Counterexample witness**: `Papers.arxiv_2404_04203.openHarmonicUnion`
- **Refutation of the literal wording**:
  `Papers.arxiv_2404_04203.exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace`

#### Amended statement

Replacing the typographical $X \setminus \mathbb{R}$ by the complement $\mathbb{R} \setminus X$
(matching the first sentence of Corollary 2) yields the intended converse for bounded subspaces,
while $\mathbb{Z} \subseteq \mathbb{R}$ shows that the boundedness hypothesis cannot be dropped:

- **Formalized statement**:
  `Papers.arxiv_2404_04203.isGCCSpace_of_isBounded_locallyConnectedSpace_compl`
- **Sharpness of boundedness (`ℤ ⊆ ℝ`)**:
  `Papers.arxiv_2404_04203.locallyConnectedSpace_compl_range_int`,
  `Papers.arxiv_2404_04203.not_isGCCSpace_range_int`

## Source & Attribution

- **Title**: *On a generalization of compact and connected spaces*
- **Authors**: Nebojša Elez and Ognjen Papaz (University of East Sarajevo)
- **Copyright**: Copyright © 2024 Nebojša Elez and Ognjen Papaz, retained under the license below.
- **Source**: <https://arxiv.org/abs/2404.04203> (formalized version: `arXiv:2404.04203v1`,
  2024-04-05, `math.GN`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 of the `CC BY 4.0` legal code
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2404_04203.lean` and
  `Papers/arxiv_2404_04203/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2404.04203v1`, translating and machine-checking
  the mathematical definitions, theorems, propositions, corollaries, lemmas, and examples in Lean 4
  (including formal counterexamples and repairs for two minor statement discrepancies documented in
  `## Formalization Notes`). No endorsement by or affiliation with the original authors is implied.

## Scope

Every definition, theorem, proposition, corollary, lemma, and example in `arXiv:2404.04203v1`
(`main.tex`, lines 1–479) is formalized with complete proofs (`0`
`sorry`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom
axioms, external pillar postulates, or unproved conjecture assumptions are used.

Standard tacit nonemptiness conventions are made explicit where mathematically required:
- In Corollary 3 (`Papers.arxiv_2404_04203.IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset`,
  `sSup_mem_range_or_exists_Ioo_subset`, and duals), `[Nonempty X]` ensures that `f(X)` is nonempty
  when forming $\sup f(X)$ and $\inf f(X)$ in $\mathbb{R}$.
- In Theorem 4 (`Papers.arxiv_2404_04203.exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace`),
  `X.Nonempty` reflects that `cantorSet × ℝ` is nonempty so any image of `cantorSet × ℝ` is nonempty.

Two minor statement discrepancies in `arXiv:2404.04203v1` (the lower index bound $m \ge n + 1$ vs.
$m \ge n^2 + 1$ in Example 3, and the typographical reversal $X \setminus \mathbb{R}$ vs.
$\mathbb{R} \setminus X$ in Corollary 2) are accompanied by both formal counterexamples to the
literal wording and complete proofs of the amended statements; see `## Formalization Notes`.

## Mathematical Overview

Elez and Papaz study two simultaneous generalizations of compact spaces and connected spaces:

1. **GCC spaces (`Papers.arxiv_2404_04203.IsGCCSpace`)**: topological spaces that cannot be
   partitioned into infinitely many nonempty open subsets. Theorem 1 establishes six equivalent
   formulations (including finite subcovers of countable clopen covers, nonempty intersections of
   decreasing nonempty clopen chains, and absence of continuous surjections onto discrete
   $\mathbb{N}$). While countably compact, compact, connected, and clopen-compact (CLP-compact)
   spaces are GCC spaces, $\omega_1$ separates GCC spaces from CLP-compact spaces (Example 1) and
   Novák's countably compact subspaces of $\beta\mathbb{N}$ show that GCC spaces are not closed
   under finite products (Example 2).
2. **CCC spaces (`Papers.arxiv_2404_04203.IsCCCSpace`)**: continuous surjective images of
   products $K \times C$ with $K$ compact and $C$ connected — equivalently, the smallest class
   containing all compact and connected spaces and closed under continuous images and arbitrary
   products. Every CCC space is a GCC space (Proposition 2), and Theorem 2 gives an intrinsic
   separation-free characterization: $X$ is a CCC space if and only if some compact subset of $X$
   meets every connected component of $X$ (proved via the Alexandroff duplicate $A(K)$ and the
   wedge sum $\bigvee_{k \in K} C_k$).
3. **Separation in $\mathbb{R}^2$ vs. coincidence on $\mathbb{R}$**: in $\mathbb{R}^2$, a ladder-type
   subspace (Example 3, repaired with $m \ge n^2 + 1$) is a GCC space whose connected components
   coincide with its quasicomponents, yet admits no compact transversal of components or
   quasicomponents and hence is not a CCC space. On $\mathbb{R}$, by contrast, GCC subspaces are
   characterized sequentially via alternating monotone sequences (Theorem 3) and via compact
   component selectors (Lemma 1), implying that the GCC and CCC classes coincide for all subspaces
   of $\mathbb{R}$ and that every nonempty GCC subspace of $\mathbb{R}$ is a continuous image of
   $\mathcal{C} \times \mathbb{R}$ where $\mathcal{C}$ is the middle-thirds Cantor set (Theorem 4).

## Section & Result Mapping

All formal declarations live in `namespace Papers.arxiv_2404_04203`:

| Source item (`arXiv:2404.04203v1`) | Module | Key Lean declarations (`Papers.arxiv_2404_04203.*`) |
|:--- |:--- |:--- |
| Intro: minimal class (`main.tex`:155, 172) | `CCC.lean` | `IsCompactConnectedGenerated`, `isCCCSpace_iff_isCompactConnectedGenerated` |
| Intro: $\{0\} \cup \bigcup_{n=1}^{\infty} (\frac{1}{n+1}, \frac{1}{n})$ (`main.tex`:156–157) | `CCC.lean` | `harmonicOpenIntervalsWithZero`, `isCCCSpace_harmonicOpenIntervalsWithZero`, `infinite_connectedComponents_harmonicOpenIntervalsWithZero` |
| Definition 1 (`main.tex`:159) | `GCC.lean` | `IsGCCSpace`, `isGCCSpace_iff` |
| Definition 2 (`main.tex`:169) | `CCC.lean` | `IsCCCSpace`, `isCCCSpace_iff` |
| Theorem 1 (1)–(6) (`main.tex`:180–206) | `GCC.lean` | `isGCCSpace_tfae`, `IsTopologicalDirectSum` |
| Proposition 1 (1–6) (`main.tex`:210–223) | `GCC.lean` | `instIsGCCSpaceOfCountablyCompactSpace`, `instIsGCCSpaceOfPreconnectedSpace`, `IsGCCSpace.of_continuous_surjective`, `isGCCSpace_of_isClopen`, `isGCCSpace_of_dense`, `isGCCSpace_of_finite_iUnion`, `isGCCSpace_of_coarser` |
| CLP-compact remarks (`main.tex`:225–226) | `GCC.lean` | `IsCLPCompactSpace`, `instIsGCCSpaceOfIsCLPCompactSpace`, `isCLPCompactSpace_of_secondCountableTopology` |
| Example 1 ($\omega_1$) (`main.tex`:227–228) | `GCCExamples.lean` | `firstUncountableOrdinal_isGCCSpace_not_isCLPCompactSpace` |
| Example 2 (Novák in $\beta\mathbb{N}$) (`main.tex`:231–234) | `GCCExamples.lean` | `novakLeft`, `novakRight`, `exists_novak_subspaces_stoneCech_nat`, `exists_isGCCSpace_not_isGCCSpace_prod` |
| Proposition 2 (`main.tex`:237–242) | `CCC.lean` | `instIsGCCSpaceOfIsCCCSpace`, `isGCCSpace_of_isCCCSpace` |
| Proposition 3 (`main.tex`:244–254) | `CCC.lean` | `IsCCCSpace.of_continuous_surjective`, `instIsCCCSpaceProd`, `instIsCCCSpacePi` |
| Theorem 2 (`main.tex`:258–324) | `CCC.lean` | `isCCCSpace_iff_exists_isCompact_inter_connectedComponent` |
| Example 3 & quasicomponent remark (`main.tex`:327–341) | `PlanarCounterexample.lean` | `isCCCSpace_example3LiteralSet`, `planarGCCNotCCCSet`, `isGCCSpace_planarGCCNotCCCSet`, `not_isCCCSpace_planarGCCNotCCCSet`, `connectedComponent_eq_quasicomponent_planarGCCNotCCCSet`, `not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet`, `euclideanGCCNotCCCSet` |
| Theorem 3 (`main.tex`:344–361) | `RealLine.lean` | `isGCCSpace_iff_alternating_monotone_tendsto`, `isGCCSpace_iff_alternating_monotone_tendsto_one_indexed` |
| Corollary 1 (`main.tex`:363–372) | `RealLine.lean` | `closure_eq_biUnion_closure_connectedComponentIn`, `closure_eq_iUnion_closure_connectedComponents` |
| Corollary 2 (`main.tex`:376–377) | `RealLine.lean` | `locallyConnectedSpace_compl_of_isGCCSpace`, `isGCCSpace_of_isBounded_locallyConnectedSpace_compl`, `exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace` |
| Corollary 3 (`main.tex`:379–380) | `RealLine.lean` | `IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset`, `IsGCCSpace.isGLB_mem_range_or_exists_Ioo_subset`, `IsGCCSpace.exists_Ici_or_Iic_subset_range` |
| Lemma 1 (`main.tex`:384–396) | `CantorSurjection.lean` | `canonicalComponentSelector`, `isGCCSpace_iff_isCompact_iUnion_component_selector` |
| GCC = CCC on $\mathbb{R}$ (`main.tex`:100, 176) | `CantorSurjection.lean` | `isGCCSpace_iff_isCCCSpace` |
| Theorem 4 (`main.tex`:398–427) | `CantorSurjection.lean` | `exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace`, `isGCCSpace_iff_exists_continuous_surjective_cantorSet_prod_real` |
