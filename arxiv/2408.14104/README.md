# Some Properties of Order-Divisor Graphs of Finite Groups (`arXiv:2408.14104v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Shafiq ur Rehman, Raheela Tahir, Farhat Noor, *Some Properties of Order-Divisor Graphs of Finite Groups*, `arXiv:2408.14104v2` (`Main-ODG-2.tex`).

### 1. Proposition 2(d) (`Main-ODG-2.tex`, lines 235–243)

- **Compiled statement (`Main-ODG-2.tex`, line 241)**: Proposition 2 summarizes results from Rehman, Baig, Imran, and Khan (Corollary 6, Corollary 7, Theorem 9, and Corollary 13, *An. Ştiinţ. Univ. "Ovidius" Constanţa Ser. Mat.* **26**(3) (2018), 29–40). Item (d) is printed as:
  > *(d) The chromatic number of $OD(\mathbb{Z}_n)$ is $n + 1$.*
- **Note**: The group $\mathbb{Z}_n$ has $n$ elements, so the simple graph $OD(\mathbb{Z}_n)$ has $n$ vertices and its chromatic number is at most $n$ for every $n \geq 1$. In Corollary 13 of Rehman, Baig, Imran, and Khan (2018), the result is stated for the cyclic group of prime-power order $\mathbb{Z}_{p^n}$ ($p$ prime), where the element orders $\{1, p, p^2, \dots, p^n\}$ form a divisibility chain of size $n + 1$ and partitioning vertices by order yields an optimal proper $(n + 1)$-coloring, so $\chi(OD(\mathbb{Z}_{p^n})) = n + 1$.
- **Lean formalization (`Papers/arxiv_2408_14104/StarBipartiteGirth.lean`)**:
  - `Papers.arxiv_2408_14104.chromaticNumber_addOrderDivisorGraph_zmod_ne_add_one` proves that for every $n \geq 1$, `(addOrderDivisorGraph (ZMod n)).chromaticNumber ≠ (n : ℕ∞) + 1` (and `chromaticNumber_addOrderDivisorGraph_zmod_two` shows `(addOrderDivisorGraph (ZMod 2)).chromaticNumber = 2`).
  - `Papers.arxiv_2408_14104.chromaticNumber_addOrderDivisorGraph_zmod_prime_pow` proves the prime-power statement from Corollary 13 of Rehman, Baig, Imran, and Khan (2018): for every prime $p$ and $n \in \mathbb{N}$, `(addOrderDivisorGraph (ZMod (p ^ n))).chromaticNumber = (n : ℕ∞) + 1`.

### 2. Branch Ordering Note in Theorem 34 (`Main-ODG-2.tex`, lines 719–774)

- In Theorem 34 (degree of a vertex $x \in D_n$ of order $m$ for even $n \geq 3$), the display on lines 721–727 lists the branches "if $m$ is odd" (line 723) and "if $m = 1$" (line 726). As made explicit in the proof (line 773), in Theorem 36 (line 802, "$m > 1, m \mid n, m\text{ is odd}$"), and in the accompanying PARI/GP implementation (line 889, `m%2==1 && m > 1`), the first branch applies to odd divisors $m > 1$, whereas $m = 1$ (the identity element) has degree $2n - 1$.

## Source & Attribution

- **Title**: *Some Properties of Order-Divisor Graphs of Finite Groups*
- **Author(s)**: Shafiq ur Rehman, Raheela Tahir, Farhat Noor
- **Copyright**: Copyright © 2024 Shafiq ur Rehman, Raheela Tahir, Farhat Noor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14104 (`arXiv:2408.14104v2`); arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, propositions, theorems, corollaries, and examples of `arXiv:2408.14104v2` (`Main-ODG-2.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Order-divisor graphs ($OD(G)$)** on general finite groups (`orderDivisorGraph G : SimpleGraph G`) and additive groups (`addOrderDivisorGraph A : SimpleGraph A`), including universal adjacency of the identity element, connectedness, lower/upper vertex relations, and the degree decomposition $\mathrm{deg}(x) = L\mathrm{deg}(x) + U\mathrm{deg}(x)$.
- **Structural and girth characterizations (Sections 2–3)**: radius $1$ and diameter $2$ (for $|G| > 2$), non-completeness for $|G| > 2$, non-isomorphism to cycle graphs, elementary abelian and unit-group star characterizations ($OD(U(n))$ is a star graph iff $n \mid 24$), prime-power cyclic chromatic number $\chi(OD(\mathbb{Z}_{p^n})) = n + 1$ (with a counterexample to the misprinted $\chi(OD(\mathbb{Z}_n)) = n + 1$ in Proposition 2(d); see `## Formalization Notes`), equivalence of star / prime non-identity orders / acyclic / bipartite (Theorem 3), path-graph characterization $|G| \in \{2, 3\}$ (Corollary 6), and girth $3$ characterizations for general finite groups, cyclic groups, abelian groups, groups of order $pq$, dihedral groups $D_n$, and direct products $E \times F$ (Theorems 7, 8, 15 and Corollaries 9, 11, 13, 14, 16).
- **Exact vertex degree and size formulas in $OD(\mathbb{Z}_n)$ and $OD(D_n)$ (Section 4)**: closed-form formulas in terms of Euler's totient function $\phi$ (`Nat.totient`) for vertex degrees, degree sums, element-order sums, and edge counts in cyclic groups $\mathbb{Z}_n$ and prime-power cyclic groups $\mathbb{Z}_{p^k}$ (Theorems 21, 29 and Corollaries 22–27, 30) and in dihedral groups $D_n$ of odd and even index $n \geq 3$ (Theorems 33–36). Section 5 of the paper consists of PARI/GP computer-algebra scripts evaluating the closed-form degree and size expressions established in Section 4.

## Module Structure

- `Papers/arxiv_2408_14104/Defs.lean`: Definitions of `orderDivisorGraph`, `addOrderDivisorGraph`, `addOrderDivisorGraphIso`, `IsComposite`, `IsLowerVertex`, `IsUpperVertex`, `lowerNeighbors`, `upperNeighbors`, `lowerDegree`, `upperDegree`, and the degree partition $\mathrm{deg}(x) = L\mathrm{deg}(x) + U\mathrm{deg}(x)$.
- `Papers/arxiv_2408_14104/StarBipartiteGirth.lean`: Section 2 and Section 3 results on radius, diameter, star graphs, bipartite and acyclic equivalences, path-graph characterization, chromatic number of $OD(\mathbb{Z}_{p^n})$, and girth of $OD(G)$ and $OD(E \times F)$.
- `Papers/arxiv_2408_14104/CyclicDegreeSize.lean`: Section 4.1 results on vertex degrees, degree sums, order sums, and graph size for $OD(\mathbb{Z}_n)$ and $OD(\mathbb{Z}_{p^k})$.
- `Papers/arxiv_2408_14104/DihedralDegreeSize.lean`: Section 4.2 results on vertex degrees and graph size for $OD(D_n)$ for odd and even $n \geq 3$.
- `Papers/arxiv_2408_14104.lean`: Top-level umbrella module re-exporting all modules of the formalization.
