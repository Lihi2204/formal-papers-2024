# Quasimodules over Bounded Lattices (`arXiv:2411.00730`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (using only the standard foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`) of the mathematical paper *Quasimodules over
bounded lattices* by Ivan Chajda and Helmut Länger (`arXiv:2411.00730`).

## Formalization Notes

The notes below record the statement discrepancies observed while formalizing
Ivan Chajda and Helmut Länger, *Quasimodules over bounded lattices* (`arXiv:2411.00730`, staged
source `main.tex`, dated 2024-11-01). Each item cites the exact
location in the compiled LaTeX source, gives a compiling Lean counterexample satisfying all
standing and local hypotheses of the paper, and points to the sharp amended Lean theorem.

### 1. Theorem 7 (`main.tex`, lines 163–182)

- **Compiled source statement**: Given a bounded lattice $\mathbf{L} = (L, \vee, \wedge, 0, 1)$,
  an arbitrary family $q_i \in L$ ($i \in I$), the canonical quasimodule
  $\mathbf{Q} = \prod_{i \in I} [0, q_i]$, and the finitely supported subquasimodule
  $\mathbf{P} \subseteq \mathbf{Q}$, the set $B := \{\vec{b}_i \mid i \in I\}$ (where
  $p_i(\vec{b}_i) = q_i$ and $p_j(\vec{b}_i) = 0$ for $j \ne i$) is stated to be a basis
  (minimal generating set) of $\mathbf{P}$.
- **Note**: If $q_k = 0$ for at least one index $k \in I$, then $\vec{b}_k =
  \vec{0} \in B$ and $\{\vec{x} \in P \mid p_k(\vec{x}) = 0\} = P$. Since every subquasimodule
  contains $\vec{0}$, removing $\vec{0}$ from $B$ still spans $P$, so $B$ is not minimal.
- **Lean counterexample**: In `Papers/arxiv_2411_00730/Defs.lean`, taking $L = \mathrm{Bool}$,
  $I = \mathrm{Fin}\;2$, and $q = ![ \bot, \top ]$ produces a nontrivial bounded lattice and a
  nontrivial subquasimodule (`CanonicalQuasimodule.nontrivial_finiteSupport_bool_finTwo`) for
  which `B` fails to be a basis (`CanonicalQuasimodule.th1_counterexample_bool_finTwo`; more
  generally `CanonicalQuasimodule.not_isBasis_basisSet_of_exists_eq_bot`).
- **Formalization**: `CanonicalQuasimodule.basisSet_isBasis_of_ne_bot` (assuming
  $\forall i \in I,\; q_i \ne \bot$) and the unconditional statement
  `CanonicalQuasimodule.basisSetNonzero_isBasis` showing that
  $\{\vec{b}_i \mid i \in I,\; q_i \ne \bot\}$ is always a basis of $\mathbf{P}$.

### 2. Lemma 15(iv) (`main.tex`, lines 288–297 and 664)

- **Compiled source statement**: For every canonical quasimodule $\mathbf{Q}$ and every non-empty
  subset $A \subseteq Q$, Lemma 15(iv) (and the remark on line 664) states that
  $A \cap A^\perp = \{\vec{0}\}$.
- **Note**: Without requiring $\vec{0} \in A$, one only has the inclusion
  $A \cap A^\perp \subseteq \{\vec{0}\}$. Whenever $A$ is non-empty and $\vec{0} \notin A$,
  $A \cap A^\perp$ is empty rather than $\{\vec{0}\}$. (For subquasimodules $P \in L(\mathbf{Q})$,
  $\vec{0} \in P$ always holds, so the characterization of splitting subquasimodules on line 664
  remains valid.)
- **Lean counterexample**: In `Papers/arxiv_2411_00730/Orthogonality.lean`, taking $L = \mathrm{Bool}$,
  $I = \mathrm{Unit}$, $L_* = [0, 1] = \mathrm{Bool}$, and $A = \{1\}$ satisfies $A \ne \emptyset$
  while $A \cap A^\perp = \emptyset \ne \{0\}$ (`CanonicalQuasimodule.lem4_iv_counterexample_bool`).
- **Formalization**: `Quasimodule.inter_orthComp_subset_singleton_bot`
  ($A \cap A^\perp \subseteq \{\bot\}$ unconditionally),
  `Quasimodule.inter_orthComp_eq_singleton_bot_iff` ($A \cap A^\perp = \{\bot\} \iff \bot \in A$),
  and `Subquasimodule.inter_orthComp_eq_singleton_zero_canonical` in
  `Papers/arxiv_2411_00730/Orthogonality.lean`.

### 3. Example 21, Subquasimodule Enumeration (`main.tex`, lines 432–454 and Fig. 3)

- **Compiled source statement**: Lines 432–454 enumerate $20$ subquasimodules $P_1, \dots, P_{20}$
  of the canonical quasimodule $\mathbf{Q} := \mathbf{N}_5 \times [0, a]$ over $\mathbf{N}_5$
  (visualized in Fig. 3).
- **Note**: The enumeration omits a $21$st subquasimodule, namely the
  $4$-element chain $\{(0, 0), (a, 0), (a, a), (c, a)\}$ (which equals $P_7 \vee P_9$ and
  $P_{13} \cap P_{14}$). It contains $(0, 0)$, is closed under componentwise join, and is closed
  under scalar multiplication by every element of $\mathbf{N}_5$ (in particular,
  $b \cdot (c, a) = (0, 0)$ and $a \cdot (c, a) = (a, a)$), while being distinct from all
  $P_1, \dots, P_{20}$. Hence $|L(\mathbf{Q})| = 21$ rather than $20$. Its orthogonal companion is
  $P_5$ and its double-orthogonal closure is $P_{17}$, so it is not closed and
  $\mathbf{L}_C(\mathbf{Q})$ still consists of the $8$ listed closed subquasimodules.
- **Lean counterexample**: In `Papers/arxiv_2411_00730/Examples.lean`, `n5ProdExtraSub` constructs
  this subquasimodule, `n5ProdExtraSub_ne_P` and `exists_subquasimodule_ne_P` prove it differs
  from all `P 0, ..., P 19`, and `card_subquasimodule_n5Prod_ne_20` refutes $|L(\mathbf{Q})| = 20$.
- **Formalization**: `eq_P_or_extra_of_subquasimodule` and `card_subquasimodule_n5Prod` establish
  the exhaustive $21$-element classification (`Fintype.card (Subquasimodule PentagonN5 N5Prod) = 21`),
  and `orthCompSub_n5ProdExtraSub` / `orthClosureSub_n5ProdExtraSub` record its orthogonal
  companion (`P 4`, i.e., $P_5$) and closure (`P 16`, i.e., $P_{17}$).

### 4. Example 21, Span Identity (`main.tex`, line 465)

- **Compiled source statement**: Line 465 states $\langle\{(0, a), (c, 0)\}\rangle = P_8$, where
  $P_8 = \{(0, 0), (a, 0), (c, 0)\}$.
- **Note**: The generator $(0, a)$ lies in $\langle\{(0, a), (c, 0)\}\rangle$
  but $(0, a) \notin P_8$. The subquasimodule generated by $\{(0, a), (c, 0)\}$ is
  $P_{17} = \{(0, 0), (0, a), (a, 0), (a, a), (c, 0), (c, a)\}$. Because $P_{17} \ne Q$, the set
  $\{(0, a), (b, 0), (c, 0)\}$ remains a $3$-element orthogonal basis of $\mathbf{Q}$.
- **Lean counterexample**: `span_n5Prod_0a_c0_ne_P7` in `Papers/arxiv_2411_00730/Examples.lean`.
- **Formalization**: `span_n5Prod_0a_c0` proves $\langle\{(0, a), (c, 0)\}\rangle = P_{17}$ (`P 16`),
  and `n5ProdBasis2_isOrthogonalBasis` confirms that $\{(0, a), (b, 0), (c, 0)\}$ is an orthogonal
  basis of $\mathbf{Q}$.

## Source & Attribution

- **Title**: *Quasimodules over bounded lattices*
- **Authors**: Ivan Chajda and Helmut Länger
- **Copyright**: Copyright © 2024 Ivan Chajda and Helmut Länger (retained under the Creative Commons
  Attribution 4.0 International license).
- **Source**: [https://arxiv.org/abs/2411.00730](https://arxiv.org/abs/2411.00730) (`arXiv:2411.00730v1`,
  `math.RA`, dated 2024-11-01; staged TeX source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source paper and this
  adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2411_00730.lean` and
  `Papers/arxiv_2411_00730/*.lean`), along with `README.md`, are an AI-generated
  formalization adapted from the source preprint. Mathematical statements and proofs have been
  translated and formalized in Lean 4, with documented statement discrepancies and sharp repairs
  recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in the compiled
source (`main.tex`, lines 78–753) are formalized in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom
axioms or megatheorems. Supporting general theory for $0$-distributive lattices and the pentagon
lattice $\mathbf{N}_5$ resides in `PaperLib.Order.Lattice.ZeroDistributive` and
`PaperLib.Order.Lattice.Pentagon` (reusing `ModularM` from
`PaperLib.Order.Lattice.ModularHeightTwo` and `PentagonN5` from
`PaperLib.Order.Lattice.IteratedOrdinalSum`).

## Module Structure

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_00730.Defs` | Quasimodules, subquasimodules, generation & bases, canonical product (Lemma 4), finite-support basis (Theorem 7) | `IsQuasimodule`, `Subquasimodule`, `Subquasimodule.span`, `Subquasimodule.IsBasis`, `IdealQuasimodule`, `CanonicalQuasimodule`, `CanonicalQuasimodule.finiteSupport`, `CanonicalQuasimodule.basisSet_isBasis_of_ne_bot`, `CanonicalQuasimodule.th1_counterexample_bool_finTwo` |
| `Papers.arxiv_2411_00730.Orthogonality` | Inner product, non-degeneracy, $0$-distributive companions (Proposition 11), $\mathbf{M}_3 \times [0, a]$ example, Galois correspondence (Remark 14), Lemma 15, Theorem 16 | `CanonicalQuasimodule.inner`, `CanonicalQuasimodule.eq_of_inner_forall_eq`, `CanonicalQuasimodule.orthCompSub`, `not_add_closed_orthComp_m3SubP`, `m3Basis_isOrthogonalBasis`, `Quasimodule.gc_orthComp`, `Quasimodule.inter_orthComp_eq_singleton_bot_iff`, `CanonicalQuasimodule.lem4_iv_counterexample_bool`, `ClosedSubquasimodule`, `ClosedSubquasimodule.orthOrderIso` |
| `Papers.arxiv_2411_00730.ProductClosed` | Projections & products (Lemma 17, Lemma 18, Theorem 19, Corollary 20), homomorphism & complete homomorphism theorems | `CanonicalQuasimodule.univ_pi_isSubquasimodule_iff`, `CanonicalQuasimodule.orthComp_eq_univ_pi`, `CanonicalQuasimodule.closedSubquasimodule_iff_exists_pi`, `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi`, `CanonicalQuasimodule.orthClosureBoundedLatticeHom`, `CanonicalQuasimodule.orthClosureCompleteLatticeHom` |
| `Papers.arxiv_2411_00730.Examples` | Example 3 ($\mathbf{N}_5$), Example 21 ($\mathbf{N}_5^n$ and complete analysis of $\mathbf{N}_5 \times [0, a]$) | `n5_not_isModularLattice`, `n5_isZeroDistributive`, `n5ClosedOrderIsoBoolProd`, `n5PowClosedOrderIso`, `card_closedSubquasimodule_n5Pow`, `P`, `n5ProdExtraSub`, `eq_P_or_extra_of_subquasimodule`, `card_subquasimodule_n5Prod`, `n5ProdBasis1_isOrthogonalBasis`, `n5ProdBasis2_isOrthogonalBasis`, `span_n5Prod_0a_c0`, `span_n5Prod_0a_c0_ne_P7`, `orthCompSub_P`, `orthClosureSub_P`, `n5ProdClosedOrderIso` |
| `Papers.arxiv_2411_00730.Splitting` | Splitting subquasimodules, $\mathbf{N}_5 \times [0, a]$ equality, $L_S \subseteq L_C$, $\mathbf{L}_6 \times \mathbf{L}_6$ separation, orthogonality & product propositions | `Quasimodule.IsSplitting`, `SplittingSubquasimodule`, `SplittingSubquasimodule.toClosed`, `CanonicalQuasimodule.n5CrossIicA_splitting_eq_closed`, `CanonicalQuasimodule.l6ProdL6_splitting_ssubset_closed`, `SplittingSubquasimodule.orth`, `CanonicalQuasimodule.univ_pi_isSplittingSubquasimodule_iff` |
| `Papers.arxiv_2411_00730` | Umbrella re-export | Re-exports all five paper modules above |
