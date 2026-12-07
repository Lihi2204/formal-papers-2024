# Counting Colored Tilings on Grids and Graphs (`arXiv:2406.16415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting Colored Tilings on Grids and Graphs* by José L. Ramírez and
Diego Villamizar (`arXiv:2406.16415v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor typographical discrepancies observed in the compiled LaTeX source
`example.tex` of `arXiv:2406.16415v1` (José L. Ramírez and Diego
Villamizar, *Counting Colored Tilings on Grids and Graphs*). Both items are typographical slips in
prose surrounding exact formulas that are themselves completely accurate.

---

### 1. Corollary 3.2 (`example.tex` lines 216–219): subscript $\mathcal{T}_3^{(2)}(K_3)$ vs $\mathcal{T}_n^{(2)}(K_3)$

- **Compiled source (`arXiv:2406.16415v1`, `example.tex` lines 216–219):**
  > **Corollary 3.2.** *The expected number for the size of the partition when the colors assigned
  > to each vertex are selected uniformly in $\mathcal{T}_3^{(2)}(K_3)$ is given by*
  > $$\frac{2^{3n-5}(37 + 19 n)}{2^{3n}}.$$

- **Discrepancy:** The prose writes the fixed index $3$ in $\mathcal{T}_3^{(2)}(K_3)$, whereas the
  displayed formula depends on the general path length $n \ge 1$ (matching $\mathcal{T}_n^{(2)}(K_3)$
  from Theorem 3.1). If read literally as the constant expectation on $\mathcal{T}_3^{(2)}(K_3)$
  for arbitrary $n$, the formula $\frac{2^{3n-5}(37 + 19 n)}{2^{3n}} = \frac{37 + 19 n}{32}$
  evaluates to $\frac{94}{32} = \frac{47}{16}$ only at $n = 3$ and differs for every $n \ne 3$
  (for instance, at $n = 1$ it gives $\frac{7}{4} \ne \frac{47}{16}$). Note also that at $n = 1$
  the exponent $3n - 5 = -2$ is negative, so $2^{3n-5}$ must be interpreted with integer exponent
  in $\mathbb{Q}$.

- **Lean counterexample & sharp amended statement (`CompleteGraphThree.lean`):**
  - Counterexample to literal $\mathcal{T}_3^{(2)}(K_3)$ reading at $n = 1$:
    `Papers.arxiv_2406_16415.k3ExpectedSize_three_ne_formula_at_one` proves
    `k3ExpectedSize 3 = 47 / 16` whereas `(2 : ℚ) ^ (3 * (1 : ℤ) - 5) * (37 + 19 * 1) / 2 ^ 3 = 7 / 4 ≠ k3ExpectedSize 3`.
  - Sharp general theorem for $\mathcal{T}_n^{(2)}(K_3)$ across all $n \ge 1$:
    `Papers.arxiv_2406_16415.k3ExpectedSize_eq_zpow` and `Papers.arxiv_2406_16415.k3ExpectedSize_eq` prove
    `k3ExpectedSize n = ((2 : ℚ) ^ (3 * (n : ℤ) - 5) * (37 + 19 * (n : ℚ))) / (2 : ℚ) ^ (3 * n)`
    and `k3ExpectedSize n = (37 + 19 * (n : ℚ)) / 32` for every `n ≥ 1`.

---

### 2. Section 1 (`example.tex` line 57): $n = 4$ vs $n = 3$ in introductory example

- **Compiled source (`arXiv:2406.16415v1`, `example.tex` lines 57–74):**
  > *For example, if $n = 4$ we have 12 configurations with exactly 4 polyominoes, see Figure 1.*
  > *(Caption of Figure 1: "Configurations of a grid $2 \times 3$ with exactly 4 polyominoes.")*

- **Discrepancy:** As confirmed both by the caption of Figure 1 ($2 \times 3$) and by the bold
  term $\bm{12 y^4} x^3$ in the Section 1 series expansion (`example.tex` lines 69–74), the count
  $12$ corresponds to $n = 3$ ($c_{2,2}(3, 4) = 12$). For $n = 4$, the number of $2$-colored
  tilings of a $2 \times 4$ grid with $4$ polyominoes is $c_{2,2}(4, 4) = 56 \ne 12$.

- **Lean witness & repaired count (`GridTwoByN.lean`):**
  - `Papers.arxiv_2406_16415.grid2Count_four_four` proves `coloredTilingCount (pathGraph 2) 2 4 4 = 56`
    (and `Papers.arxiv_2406_16415.grid2Count_four_four_ne_twelve` records `coloredTilingCount (pathGraph 2) 2 4 4 ≠ 12`).
  - `Papers.arxiv_2406_16415.grid2Count_three_four` proves the intended $n = 3$ count
    `coloredTilingCount (pathGraph 2) 2 3 4 = 12`.

## Source & Attribution

- **Title:** Counting Colored Tilings on Grids and Graphs
- **Authors:** José L. Ramírez (Universidad Nacional de Colombia) and Diego Villamizar
  (Universidad Sergio Arboleda)
- **Copyright:** Copyright © 2024 José L. Ramírez and Diego Villamizar, retained under CC BY 4.0
- **Source:** https://arxiv.org/abs/2406.16415v1 — formalized version `arXiv:2406.16415v1`
  (published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 403, GASCom 2024,
  pp. 164–168, https://doi.org/10.4204/EPTCS.403.33)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available" without warranties or conditions of any kind; see
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2406_16415.lean` and
  `Papers/arxiv_2406_16415/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2406.16415v1`, translating the paper's
  mathematical definitions, generating-function identities, and proofs into machine-checked Lean 4
  code. No endorsement by, or affiliation with, the original authors or copyright holders is
  implied.

## Mathematical Scope

This formalization covers all definitions, functional equations, generating-function identities,
series expansions, and expectation formulas in `arXiv:2406.16415v1` under standard Lean axioms,
with zero imported megatheorems, zero open-conjecture hypotheses, and zero unformalized sections:

1. **Graph products, $k$-colored partitions, and generating functions (`Basic.lean`, Section 2):**
   - Grid graphs $L_{m,n} = P_m \mathbin{\square} P_n$ (`Papers.arxiv_2406_16415.gridGraph`) built on Mathlib's
     Cartesian product `SimpleGraph.boxProd` and path graph `SimpleGraph.pathGraph`.
   - Neighboring vertex subsets (`Papers.arxiv_2406_16415.AreNeighborSets`) and $k$-colored partitions of any
     finite simple graph (`Papers.arxiv_2406_16415.ColoredPartition`), where each part induces a connected
     subgraph and neighboring parts receive distinct colors in `Fin k`.
   - Canonical bijection `Papers.arxiv_2406_16415.coloredPartitionEquivColoring` between $k$-colored partitions
     of $G$ and arbitrary vertex colorings `V → Fin k` via connected components of the
     monochromatic subgraph `Papers.arxiv_2406_16415.monoSubgraph`, establishing
     $|\mathcal{T}(G, k)| = k^{|V|}$ (`Papers.arxiv_2406_16415.card_coloredPartition`) and
     $\rho(T) = |\pi_0(G_{\mathrm{mono}})|$ (`Papers.arxiv_2406_16415.ColoredPartition.size_eq_card_monoComponents`).
   - Bivariate generating functions $C_G^{(k)}(x, y)$ (`Papers.arxiv_2406_16415.coloredTilingGenFun`) and
     $C_m^{(k)}(x, y)$ (`Papers.arxiv_2406_16415.gridColoredTilingGenFun`) in `PowerSeries (Polynomial ℤ)`,
     with $C_m^{(k)}(x, y) = C_{P_m}^{(k)}(x, y)$ (`Papers.arxiv_2406_16415.gridColoredTilingGenFun_eq`,
     Equation (1)).

2. **Complete-graph prism slice decomposition (`PrismDecomposition.lean`, Section 3):**
   - General column-extension recursion `Papers.arxiv_2406_16415.card_monoComponents_completeGraph_boxProd_snoc`
     for monochromatic connected components on $K_m \mathbin{\square} P_n$ for arbitrary $m, k, n$,
     formalizing the topological slice decomposition underlying both $K_3 \mathbin{\square} P_n$
     and $P_2 \mathbin{\square} P_n = K_2 \mathbin{\square} P_n$.

3. **Section 1 — $2 \times n$ bicolored grids (`GridTwoByN.lean`):**
   - Rational bivariate generating function
     $$C_2^{(2)}(x, y) = \frac{2xy(1 + y - x(1 - y)(1 - 2y))}{1 - x(2 + y + y^2) + x^2(1 - y)(1 - 5y^2 - 2y(1 - 2y))}$$
     (`Papers.arxiv_2406_16415.grid2GenFun_mul_denom`, `Papers.arxiv_2406_16415.grid2GenFun_eq_mul_inv`), initial series
     terms through $x^4$ (`Papers.arxiv_2406_16415.grid2GenFun_coeff_one`–`Papers.arxiv_2406_16415.grid2GenFun_coeff_four`),
     and exact coefficients $c_{2,2}(3, 4) = 12$ (`Papers.arxiv_2406_16415.grid2Count_three_four`) and
     $c_{2,2}(4, 4) = 56$ (`Papers.arxiv_2406_16415.grid2Count_four_four`).

4. **Section 3.1 — $K_3 \mathbin{\square} P_n$ generating function and expected size (`CompleteGraphThree.lean`):**
   - **Theorem 3.1 (`teo2col`):** Partition of $\mathcal{T}_n^{(2)}(K_3)$ into $\mathcal{A}_n$
     (monochromatic last triangle) and $\mathcal{B}_n$ (bichromatic last triangle), coupled linear
     functional equations (`Papers.arxiv_2406_16415.k3MonoGenFun_eq`, `Papers.arxiv_2406_16415.k3BiGenFun_eq`) matching
     Tables 1 and 2, the closed-form bivariate generating function
     $$C_{K_3}^{(2)}(x, y) = \frac{2xy\bigl(1 + 3y - x(3 - 7y + 4y^2)\bigr)}{1 - x(4 + 3y + y^2) + x^2(3 - 7y + 3y^2 + y^3)}$$
     (`Papers.arxiv_2406_16415.k3GenFun_mul_denom`, `Papers.arxiv_2406_16415.k3GenFun_eq_mul_inv`), total count
     $[x^n]T(x, 1) = 8^n$ (`Papers.arxiv_2406_16415.k3GenFun_eval_one_coeff`), and explicit series terms
     through $x^4$ (`Papers.arxiv_2406_16415.k3GenFun_coeff_one`–`Papers.arxiv_2406_16415.k3GenFun_coeff_four`,
     `Papers.arxiv_2406_16415.k3Count_three_six`).
   - **Corollary 3.2 (`expval1`):** Exact expected partition size on $\mathcal{T}_n^{(2)}(K_3)$ for
     all $n \ge 1$ (`Papers.arxiv_2406_16415.k3ExpectedSize_eq_zpow`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq`):
     $$\mathbb{E}[\rho] = \frac{2^{3n-5}(37 + 19 n)}{2^{3n}} = \frac{37 + 19 n}{32}.$$

## Module Mapping

| Source section (`arXiv:2406.16415v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: Introduction ($2 \times n$ bicolored grids) | `Papers.arxiv_2406_16415.GridTwoByN` | `Papers.arxiv_2406_16415.grid2GenFun_mul_denom`, `Papers.arxiv_2406_16415.grid2GenFun_eq_mul_inv`, `Papers.arxiv_2406_16415.grid2GenFun_coeff_one`–`Papers.arxiv_2406_16415.grid2GenFun_coeff_four`, `Papers.arxiv_2406_16415.grid2Count_three_four` |
| Section 2: Colored Tilings of Grids | `Papers.arxiv_2406_16415.Basic` | `Papers.arxiv_2406_16415.gridGraph`, `Papers.arxiv_2406_16415.AreNeighborSets`, `Papers.arxiv_2406_16415.ColoredPartition`, `Papers.arxiv_2406_16415.coloredPartitionEquivColoring`, `Papers.arxiv_2406_16415.coloredTilingGenFun`, `Papers.arxiv_2406_16415.gridColoredTilingGenFun_eq` |
| Section 3: Complete-graph prism slice recursion | `Papers.arxiv_2406_16415.PrismDecomposition` | `Papers.arxiv_2406_16415.sliceColors`, `Papers.arxiv_2406_16415.newSliceComponents`, `Papers.arxiv_2406_16415.card_monoComponents_completeGraph_boxProd_one`, `Papers.arxiv_2406_16415.card_monoComponents_completeGraph_boxProd_snoc` |
| Section 3.1: The case $m = 3$ (Theorem 3.1 & Corollary 3.2) | `Papers.arxiv_2406_16415.CompleteGraphThree` | `Papers.arxiv_2406_16415.k3MonoGenFun_eq`, `Papers.arxiv_2406_16415.k3BiGenFun_eq`, `Papers.arxiv_2406_16415.k3GenFun_mul_denom`, `Papers.arxiv_2406_16415.k3GenFun_eq_mul_inv`, `Papers.arxiv_2406_16415.k3GenFun_eval_one_coeff`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq_coloring_avg`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq_zpow`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq` |

See `## Formalization Notes` for two minor typographical notes recorded during formalization.
