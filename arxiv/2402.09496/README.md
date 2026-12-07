# A Characterization of Permutability of 2-Uniform Tolerances on Posets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.09496` (submitted 2024-02-14) by Ivan Chajda and Helmut Länger. All definitions, lemmas, remarks, theorems, and concrete Hasse-diagram examples in the compiled manuscript (`main.tex`, Sections 1–4 and Figures 1–3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems. Two minor source discrepancies—the missing $T \neq P^2$ (equivalently $|P| \neq 2$) hypothesis in Lemma 3.1(ii) on the 2-element antichain, and a missing square in the final summand $\{i, 1\}^2$ of $T$ in Example 4.2—are documented with a machine-checked counterexample and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

Notes on mathematical discrepancies and typographical details observed while formalizing
Ivan Chajda and Helmut Länger, *"A characterization of permutability of $2$-uniform tolerances on
posets"* (`arXiv:2402.09496`, `main.tex`).

### 1. Missing $T \neq P^2$ (or $|P| \neq 2$) Hypothesis in Lemma 3.1(ii)

- **Source location**: `main.tex`, Section 3, Lemma 3.1(ii).
- **Summary of discrepancy**: Lemma 3.1(ii) asserts that if $\mathbf{P} = (P, \le)$ is a poset,
  $T$ is a $2$-uniform tolerance on $\mathbf{P}$, and $(a, b) \in T$, then $a = b$, $a \prec b$,
  or $b \prec a$. At the start of the proof, the text states: *"Without loss of generality,
  assume $|P| > 2$. Then $T \ne P^2$."* For part~(i), assuming $|P| > 2$ is indeed without loss
  of generality because an element with two distinct lower or upper $T$-neighbors requires at
  least three distinct elements in $P$. For part~(ii), however, when $|P| = 2$ and $\mathbf{P}$ is
  the $2$-element antichain $P = \{0, 1\}$, the total relation $T = P^2$ satisfies reflexivity,
  symmetry, (1), and (2) trivially, and satisfies (3) and (4) vacuously (because both conditions
  explicitly assume $T \neq P^2$). Its unique maximal block is $P$ itself, which has cardinality
  $2$, so $T$ is a $2$-uniform tolerance on $\mathbf{P}$, yet $(0, 1) \in T$ while $0 \neq 1$,
  $0 \not\prec 1$, and $1 \not\prec 0$.
- **Counterexample in Lean**: `Papers.arxiv_2402_09496.lemma1_ii_counterexample` (in
  `Papers/arxiv_2402_09496/Basic.lean`), instantiated on the genuine discrete partial order
  `Order.TwoAntichain` with total tolerance `⊤` (`Order.top_isTwoUniform_twoAntichain` and
  `Order.not_eq_or_covBy_twoAntichain`).
- **Adjusted formulation and downstream impact**: Adding $T \neq P^2$ (formalized as
  `Papers.arxiv_2402_09496.lemma1_ii` with `T ≠ ⊤`, and equivalently
  `Papers.arxiv_2402_09496.lemma1_ii_of_card_ne_two` with `Nat.card P ≠ 2`, or excluding the
  $2$-element antichain) makes the statement true in full generality. Every application of
  Lemma 3.1(ii) in the proof of Theorem 3.3 takes place in a configuration containing
  at least three distinct elements of $P$ (which forces $T \neq P^2$), so Theorem 3.3 itself holds
  as stated without additional hypotheses.

### 2. Typographical Note in Section 4, Example 4.2

- **Source location**: `main.tex`, Section 4, Example 4.2.
- **Note**: In the displayed definition of $T$ in Example 4.2, the final summand is printed as
  $\{i, 1\}$ rather than $\{i, 1\}^2$, whereas the matching summand in $S$ is printed as
  $\{i, 1\}^2$ and the displayed composition $T \circ S$ includes $T \cup S$ (which requires
  $(1, 1) \in T$ by reflexivity and $(i, 1), (1, i) \in T$). The Lean formalization
  (`Papers.arxiv_2402_09496.example2T` in `Papers/arxiv_2402_09496/Example2.lean`) uses the
  intended block $\{i, 1\}^2$.

## Source & Attribution

- **Title**: *A characterization of permutability of 2-uniform tolerances on posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2024 Ivan Chajda, Helmut Länger (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2402.09496 (`arXiv:2402.09496v1`, 2024-02-14); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2402_09496.lean`, `Papers/arxiv_2402_09496/Basic.lean`, `Papers/arxiv_2402_09496/MainTheorem.lean`, `Papers/arxiv_2402_09496/FiniteTolerances.lean`, `Papers/arxiv_2402_09496/Example1.lean`, `Papers/arxiv_2402_09496/Example2.lean`, `Papers/arxiv_2402_09496/Example3.lean`, and reusable poset tolerance infrastructure in `PaperLib/Order/Tolerance/Basic.lean`) and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

A *tolerance* $T$ on a partially ordered set $\mathbf{P} = (P, \le)$ is a reflexive, symmetric binary relation compatible with all existing binary joins and meets and satisfying two local bounding axioms whenever $T \neq P^2$:
1. For $(x, y), (y, z) \in T$, there exist $u \le x, y, z \le v$ with $(u, y), (y, v) \in T$.
2. For $(x, y) \in T$, there exist $z \le x, y \le u$ with $(z, u) \in T$ and $(v, z), (v, u) \in T$ for every $v$ related to both $x$ and $y$.

A *block* of $T$ is a maximal subset $B \subseteq P$ satisfying $B^2 \subseteq T$. By Zorn's Lemma every $T$-coherent subset extends to a block, $T = \bigcup_{B \in P/T} B^2$, and every block of a poset tolerance is order-convex. A tolerance $T$ is *$2$-uniform* when every block of $T$ has cardinality $2$. For $a, b \in P$, $a$ is a *lower $T$-neighbor* of $b$ (and $b$ is an *upper $T$-neighbor* of $a$) when $a \prec b$ and $(a, b) \in T$.

The formalization establishes the complete progression of Chajda and Länger's paper:
- **Basic structure of $2$-uniform tolerances (Section 3, Lemma 3.1)**: Every element $a \in P$ has at most one lower $T$-neighbor and at most one upper $T$-neighbor (`lemma1_i`). Whenever $T \neq P^2$ (equivalently $|P| \neq 2$), any $(a, b) \in T$ satisfies $a = b$, $a \prec b$, or $b \prec a$ (`lemma1_ii` and `lemma1_ii_of_card_ne_two`), while on the 2-element antichain `Order.TwoAntichain` the universal tolerance $T = P^2$ is $2$-uniform and violates the covering dichotomy (`lemma1_ii_counterexample`).
- **Amicability on posets and lattices (Section 3, Conditions (5)–(8) and Remark 3.2)**: Defining split and adherent $(T, S)$-bottoms and $(T, S)$-tops, $T$-tops, and $T$-bottoms, two tolerances $T, S$ are *amicable* (`Amicable T S`) if they satisfy common-neighbor exchange conditions `(5)`–`(6)` and neighbor propagation `(7)`–`(8)` for $(T, S)$-tops and $(T, S)$-bottoms. On any lattice, any two $2$-uniform tolerances automatically satisfy `(5)` via $a \vee b$ (`lattice_amicableCond5`) and `(6)` via $a \wedge b$ (`lattice_amicableCond6`), so amicability reduces to `(7)` and `(8)` (`remark1_lattice_amicable_iff`).
- **Permutability characterization (Section 3, Theorem 3.3)**: For any two $2$-uniform tolerances $T, S$ on a poset $\mathbf{P}$, relational permutability $T \circ S = S \circ T$ implies amicability unconditionally (`amicable_of_permutes`), and when $\mathbf{P}$ contains no infinite chain, amicability implies $T \circ S = S \circ T$ (`permutes_of_amicable`), yielding `permutes_iff_amicable`.
- **Concrete non-lattice examples (Section 4, Examples 4.1–4.3 and Figures 1–3)**: Explicit formalizations of the 9-, 12-, and 6-element non-lattice posets of Figures 1–3 (`Example1Poset`, `Example2Poset`, `Example3Poset`), proving $2$-uniformity of the specified tolerances, computing the exact relational compositions $T \circ S$ and $S \circ T$, establishing permutability and amicability in Examples 4.1 and 4.2, and proving non-permutability and failure of condition `(5)` in Example 4.3.

## Module Mapping

| Source section (`arXiv:2402.09496`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 2 (poset tolerances, blocks, order-convexity, $2$-uniformity, $T$-neighbors) | `PaperLib/Order/Tolerance/Basic.lean` | `Order.Tolerance`, `Order.Tolerance.dual`, `Order.Tolerance.ofLattice`, `Order.Tolerance.IsBlock`, `Order.Tolerance.exists_isBlock_superset`, `Order.Tolerance.IsBlock.ordConnected`, `Order.Tolerance.IsTwoUniform`, `Order.Tolerance.IsLowerNeighbor`, `Order.Tolerance.IsUpperNeighbor`, `Order.TwoAntichain`, `Order.fin3AdjTolerance` |
| Section 3, Lemma 3.1, $(T,S)$-extremal neighbors, amicability `(5)`–`(8)`, Remark 3.2 | `Papers/arxiv_2402_09496/Basic.lean` | `Papers.arxiv_2402_09496.lemma1_i`, `Papers.arxiv_2402_09496.lemma1_ii`, `Papers.arxiv_2402_09496.lemma1_ii_of_card_ne_two`, `Papers.arxiv_2402_09496.lemma1_ii_counterexample`, `Papers.arxiv_2402_09496.IsTSTop`, `Papers.arxiv_2402_09496.IsTSBottom`, `Papers.arxiv_2402_09496.Amicable`, `Papers.arxiv_2402_09496.lattice_amicableCond5`, `Papers.arxiv_2402_09496.lattice_amicableCond6`, `Papers.arxiv_2402_09496.remark1_lattice_amicable_iff` |
| Section 3, Theorem 3.3 | `Papers/arxiv_2402_09496/MainTheorem.lean` | `Papers.arxiv_2402_09496.Permute`, `Papers.arxiv_2402_09496.amicable_of_permutes`, `Papers.arxiv_2402_09496.permutes_of_amicable`, `Papers.arxiv_2402_09496.permutes_iff_amicable` |
| Section 4, finite tolerance decision procedures | `Papers/arxiv_2402_09496/FiniteTolerances.lean` | `Papers.arxiv_2402_09496.IsToleranceRel`, `Papers.arxiv_2402_09496.toleranceOfBool_valid`, `Papers.arxiv_2402_09496.isTwoUniformOfBlocks` |
| Section 4, Example 4.1 and Figure 1 | `Papers/arxiv_2402_09496/Example1.lean` | `Papers.arxiv_2402_09496.Example1Poset`, `Papers.arxiv_2402_09496.example1_permutes`, `Papers.arxiv_2402_09496.example1_amicable` |
| Section 4, Example 4.2 and Figure 2 | `Papers/arxiv_2402_09496/Example2.lean` | `Papers.arxiv_2402_09496.Example2Poset`, `Papers.arxiv_2402_09496.example2_permutes`, `Papers.arxiv_2402_09496.example2_amicable` |
| Section 4, Example 4.3 and Figure 3 | `Papers/arxiv_2402_09496/Example3.lean` | `Papers.arxiv_2402_09496.Example3Poset`, `Papers.arxiv_2402_09496.example3_not_permutes`, `Papers.arxiv_2402_09496.example3_not_amicable` |
| Paper root module | `Papers/arxiv_2402_09496.lean` | Re-exports `PaperLib.Order.Tolerance.Basic` and all `Papers.arxiv_2402_09496` modules |
