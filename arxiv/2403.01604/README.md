# Formalization of `arXiv:2403.01604`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics*
(`arXiv:2403.01604v1`).

## Scope

Every compiled definition, lemma, theorem, corollary, remark, and finite-space example of
`main.tex` is formalized inside `namespace Papers.arxiv_2403_01604`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical
generalized-open carriers (`IsRegularOpen`, `IsDeltaOpen`, `IsDeltaClosed`, `deltaClosure`,
`deltaInterior`, `IsBetaOpen`, `IsBetaClosed`, `betaClosure`, `IsEStarOpen`, `IsEStarClosed`,
`eStarClosure`, `eStarInterior`) from `PaperLib.Topology.Separation.Semiregular`,
`PaperLib.Topology.GeneralizedOpen.DeltaOpen`, and
`PaperLib.Topology.GeneralizedOpen.EStarOpen`.

- **Source discrepancy repaired:** Literal Theorem 2.5 `(a) → (c)` (`main.tex:129-134`, citing
  Farhan & Yang 2015) fails as stated because condition `(c)` quantifies over all $e^*$-open sets
  rather than open sets. Both the disproof on an $e^*$-regular ultrafilter double-limit space
  (`Papers.arxiv_2403_01604.not_theorem2_5_literal`) and the sharp repaired equivalence
  (`Papers.arxiv_2403_01604.isEStarRegularSpace_tfae_repaired`) are proved under standard Lean
  axioms; see [Formalization Notes](#formalization-notes).
- **Open question:** Question 5.14 (`main.tex:728-730`) asks whether an $S$-$e^*$-continuous
  function need not be $\theta$-$S$-$e^*$-continuous without claiming an answer.

## Module Map

- [`Papers/arxiv_2403_01604.lean`](Papers/arxiv_2403_01604/): root export module.
- [`Preliminaries.lean`](Papers/arxiv_2403_01604/Preliminaries.lean): Section 2 (`main.tex:87-180`) together with Lemma
  4.18, Definition 4.22, and Remark 4.23 — $e^*$-regular sets, $e^*$-$\theta$-closure,
  $e^*$-$\theta$-open/closed sets, Theorems 2.1, 2.3, 2.5 (repaired), 2.7, 2.9, 2.13, 2.14,
  Corollary 2.2, Remarks 2.8 and 2.10, and weakly/strongly $e^*$-irresolute maps.
- [`Theorem25Counterexample.lean`](Papers/arxiv_2403_01604/Theorem25Counterexample.lean): ultrafilter double-limit space
  `ultrafilterDoubleLimitTopology` on `ℕ ⊕ Bool`, non-vacuity witness
  `isEStarRegularSpace_ultrafilterDoubleLimit`, and disproof `not_theorem2_5_literal` of literal
  Theorem 2.5 `(a) → (c)`.
- [`EStarThetaOpen.lean`](Papers/arxiv_2403_01604/EStarThetaOpen.lean): Section 3 (`main.tex:184-254`) —
  $\theta$-complement $e^*$-open/closed sets (Definition 3.1, Remark 3.2), Theorems 3.3–3.5, and
  Corollary 3.6.
- [`SeparationAxioms.lean`](Papers/arxiv_2403_01604/SeparationAxioms.lean): Section 4 (`main.tex:255-591`) —
  $e^*$-$\theta$-$D$-sets (Definition 4.1, Remark 4.2), separation axioms $e^*\theta$-$T_i$ and
  $e^*$-$\theta$-$D_i$ for $i \in \{0, 1, 2\}$ (Definitions 4.4–4.9, Remark 4.10, Theorems
  4.11–4.12, Corollary 4.13), $e^*$-$\theta$-neighborhoods and $e^*$-$\theta$-cc points
  (Definitions 4.14–4.15, Theorem 4.16), quasi $e^*$-$\theta$-closed sets and
  $e^*$-$\theta$-$T_{1/2}$ spaces (Definitions 4.17 and 4.20, Theorems 4.19 and 4.21), and
  preservation under weakly $e^*$-irresolute maps (Theorems 4.24–4.26).
- [`KernelAndContinuity.lean`](Papers/arxiv_2403_01604/KernelAndContinuity.lean): Section 5 (`main.tex:592-931`) —
  $e^*$-$\theta$-kernels and slightly $e^*$-$\theta$-$R_0$ spaces (Definitions 5.1 and 5.4,
  Theorems 5.7–5.9), $S$-, $\theta$-$S$-$e^*$-, and $S$-$e^*$-continuity and $e^*$-open maps
  (Definitions 5.10–5.11, Remark 5.12, Theorem 5.15), strongly $e^*$-$\theta$-closed graphs and
  $e^*$-$T_1$ spaces (Definitions 5.16 and 5.18, Lemma 5.17, Theorems 5.19–5.20, Corollary 5.21),
  and composition/restriction theorems (Theorems 5.22–5.24).
- [`EStarR1.lean`](Papers/arxiv_2403_01604/EStarR1.lean): Section 6 (`main.tex:933-1090`) — $e^*$-$R_1$ spaces (Definition
  6.1), characterizations via singleton $e^*$-$\theta$-closures (Theorems 6.4–6.5), and preservation
  under $\theta$-$S$-$e^*$-continuous surjections (Theorem 6.6).
- [`Examples.lean`](Papers/arxiv_2403_01604/Examples.lean): all six finite-space examples and separation remarks — Examples
  2.12 (Remark 2.11), 4.3 (Remark 4.2), 5.3 (Remark 5.2), 5.6 (Remark 5.5), 5.13, and 6.3
  (Remark 6.2).

## Source & Attribution

- **Title**: *On $e^*$-$\theta$-$D$-sets and Related Topics*
- **Author(s)**: D. Akalın, M. Özkoç
- **Copyright**: Copyright © 2024 D. Akalın, M. Özkoç (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01604 (`arXiv:2403.01604v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics* (`arXiv:2403.01604v1`,
`main.tex`).

### 1. Theorem 2.5 (`main.tex:129-134`, citing Farhan & Yang 2015)

**Compiled statement.** Theorem 2.5 states that for a topological space $X$, the following three
conditions are equivalent:

- $(a)$ $X$ is $e^*$-regular;
- $(b)$ for each $x \in X$ and each open set $U$ containing $x$, there exists $V \in e^*O(X)$ with
  $x \in V \subseteq e^*\text{-}\mathrm{cl}(V) \subseteq U$;
- $(c)$ for each subset $U \in e^*O(X)$ and each $x \in U$, there exists $V \in e^*R(X)$ with
  $x \in V \subseteq U$.

**Discrepancy.** Condition $(c)$ quantifies over all $e^*$-open subsets $U \in e^*O(X)$ rather than
only over open subsets $U \in O(X)$. As stated, the implication $(a) \Rightarrow (c)$ is false.

**Counterexample (proved under standard Lean axioms).** Let $X = \mathbb{N} \oplus \mathrm{Bool}$
with the topology `Papers.arxiv_2403_01604.ultrafilterDoubleLimitTopology` induced by the
non-principal ultrafilter `Filter.hyperfilter ℕ`: every point `Sum.inl n` is isolated, while a
subset containing either `Sum.inr false` or `Sum.inr true` is open iff it contains both limit
points and its intersection with $\mathbb{N}$ lies in `Filter.hyperfilter ℕ`.

- This space is regular and zero-dimensional, and in particular $e^*$-regular
  (`Papers.arxiv_2403_01604.isEStarRegularSpace_ultrafilterDoubleLimit`).
- The subset $W = X \setminus \{\mathrm{Sum.inr\ true}\}$ is dense, hence $\delta$-dense, hence
  $e^*$-open, and contains `Sum.inr false`.
- However, no $e^*$-regular subset $V$ satisfies `Sum.inr false ∈ V ⊆ W`: any subset $V$
  separating `Sum.inr false` from `Sum.inr true` either has $\{n \mid \mathrm{Sum.inl}\ n \in V\}$
  outside the ultrafilter (violating $e^*$-openness of $V$) or inside the ultrafilter (violating
  $e^*$-openness of $V^c$, hence $e^*$-closedness of $V$).

This disproof is formalized in `Papers.arxiv_2403_01604.not_theorem2_5_literal`
(`Papers/arxiv_2403_01604/Theorem25Counterexample.lean`).

**Sharp repair and downstream impact.** Replacing $U \in e^*O(X)$ in $(c)$ by $U \in O(X)$ restores
the exact equivalence $(a) \Leftrightarrow (b) \Leftrightarrow (c')$, formalized in
`Papers.arxiv_2403_01604.isEStarRegularSpace_tfae_repaired`
(`Papers/arxiv_2403_01604/Preliminaries.lean`), while the sound implication $(c) \Rightarrow (a)$
is proved in
`Papers.arxiv_2403_01604.isEStarRegularSpace_of_forall_isEStarOpen_exists_isEStarRegular`. No
subsequent result in Sections 3–6 depends on the false implication $(a) \Rightarrow (c)$.

### 2. Theorem 4.16 (`main.tex:379-396`): explicit `[Nontrivial X]` hypothesis

Theorem 4.16 states that if a topological space $X$ is $e^*$-$\theta$-$D_1$, then $X$ has no
$e^*$-$\theta$-cc-point. Its proof (`main.tex:384`) begins by picking distinct points $x, y \in X$
($x \neq y$), tacitly assuming that $X$ has at least two points. On a one-point space $X = \{x\}$,
the $e^*$-$\theta$-$D_1$ condition holds vacuously while the unique point $x$ has only $X$ as an
$e^*$-$\theta$-neighborhood, so $x$ is an $e^*$-$\theta$-cc-point. The formalization
`Papers.arxiv_2403_01604.not_isEStarThetaCCPoint_of_isEStarThetaD1`
(`Papers/arxiv_2403_01604/SeparationAxioms.lean`) therefore adds the explicit `[Nontrivial X]`
typeclass hypothesis.

### 3. Minor typographical corrections in definitions

Three typographical slips in the source manuscript's definitions are silently normalized to match
the authors' proofs and standard definitions in the cited literature:

- **`eStarThetaClosure`** (`main.tex:99-101`, `Papers/arxiv_2403_01604/Preliminaries.lean`): the
  cluster-point condition is printed as $e^*\text{-}\mathrm{cl}(U) \cap A = \emptyset$ and is
  formalized as $e^*\text{-}\mathrm{cl}(U) \cap A \neq \emptyset$, matching the paper's own usage
  throughout (e.g., Theorem 3.5, Lemma 4.18, and Theorems 4.19, 6.4, and 6.5).
- **`IsEStarThetaT0`** (Definition 4.7, `main.tex:284-286`,
  `Papers/arxiv_2403_01604/SeparationAxioms.lean`): the definition of $e^*\theta$-$T_0$ is printed
  with "and" (duplicating Definition 4.8 for $e^*\theta$-$T_1$) and is formalized with the intended
  disjunctive "or", matching Remark 4.10 and Theorems 4.11–4.12.
- **`IsStronglyEStarIrresolute`** (Definition 4.22, `main.tex:518-520`,
  `Papers/arxiv_2403_01604/Preliminaries.lean`): the condition for strong $e^*$-irresoluteness is
  printed as $f[e^*\text{-}\mathrm{cl}(V)] \subseteq V$ (applying $f$ to a subset of the codomain
  $Y$) and is formalized as $f[e^*\text{-}\mathrm{cl}(U)] \subseteq V$.
