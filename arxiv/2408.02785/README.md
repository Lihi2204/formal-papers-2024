# Splitting of Homotopy Idempotents Revisited (`arXiv:2408.02785v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jerzy Dydak, *Splitting of homotopy idempotents revisited*
(`arXiv:2408.02785v2`, 2024).

## Source & Attribution

- **Title**: *Splitting of homotopy idempotents revisited*
- **Author(s)**: Jerzy Dydak
- **Copyright**: Copyright © 2024 Jerzy Dydak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02785 (`arXiv:2408.02785v2`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, exercise, and conjecture/question
  statement in Sections 1–6 of `main.tex` (`arXiv:2408.02785v2`) is
  formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Four local mathematical discrepancies in the compiled preprint (printed exponents in Lemma 3.4
  and Corollary 3.5, the printed equivalence relation in Section 6, and ambient vs. subspace
  connectivity in the definition of $\pi_n(X, A)$ for $n > 1$) are disproved with formal
  counterexamples and sharply repaired in Lean; see `## Formalization Notes` below. All downstream
  theorems hold under the sharp repairs.
- Open Conjecture 5.4 is stated as a canonical `Prop` definition
  (`AlgebraicTopology.FiniteTestHomotopyEquivalenceConjecture` /
  `AlgebraicTopology.FiniteTestHomotopyEquivalenceConjectureUniv` in
  `PaperLib/AlgebraicTopology/Homotopy/FiniteTestEquivalence.lean`), and Question 5.7 is formalized as
  `Papers.arxiv_2408_02785.UniversalGroupObstructionExists`.
- Question 5.2 (asking for a more elementary proof of Lemma 5.1 avoiding spectral sequences) is
  answered affirmatively in `DimensionLemma.lean` via an iterated short-exact-sequence induction on
  the rank $n$ of $\pi_1(K) \cong \mathbb{Z}^n$.

## Module Map

Entry point: `Papers/arxiv_2408_02785.lean` (`Papers.arxiv_2408_02785`).

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §1, §2 (Defs. 2.1, 2.3) | `IsHomotopyIdempotent`, `SplitsHomotopyIdempotent`, `IsPointedHomotopyIdempotent`, `SplitsPointedHomotopyIdempotent`, `TelescopeSeq`, `Telescope`, `telescopeRay`, `telescopeDown`, `telescopeUp`, `telescopeIdempotent` |
| `TelescopeCover.lean` | §2 (Lemma 2.2) | `universalLiftSeq`, `universalCoverTelLift`, `universalCoverTelLift_incl_smul`, `universalCoverOfTel`, `universalCoverOfTel_self` |
| `Telescope.lean` | §2 (Ex. 2.4, Lemmas 2.5–2.6, Cor. 2.7) | `splitting_homotopyEquiv_telescope`, `firstGeometricObstruction`, `finiteComplexesLemma`, `pointedIdempotents_cellular`, `splitsHomotopyIdempotent_of_isPointedHomotopyIdempotent` |
| `ThompsonAlgebra.lean` | §3 (Lemmas 3.1–3.4, Cors. 3.5–3.6, Lemma 3.7), §5 (Lemma 5.5) | `freeAbelianSubgroupsOfF`, `l4HellerFreyd`, `l2HellerFreyd`, `generalConjugation`, `superConjugation`, `basicIdempotentResult`, `t1HellerFreyd`, `freeGroupEndomorphism_conjugate_id`, plus printed-exponent counterexamples |
| `UnpointedObstruction.lean` | §4 (Lemmas 4.1–4.2) | `sufficientConditionForSplitting`, `inducedThompsonHom`, `algebraicObstruction`, `algebraicObstruction_unpointed`, `stageFundamentalGroupHom_comp_inducedThompsonHom_injective` |
| `DimensionLemma.lean` | §5 (Lemma 5.1, Question 5.2) | `chainShiftStep`, `dimensionLemma_covering`, `dimensionLemma`, `dimensionLemma_connected`, `dimensionLemma_typeZero`, `dimensionLemma_circle_witness` |
| `OneDimEquivalence.lean` | §5 (Conjecture 5.4, Cor. 5.6, Question 5.7) | `conjecture54_implies_mainResult`, `oneDimConnected_finiteTest_homotopyEquiv`, `oneDim_finiteTest_homotopyEquiv`, `infiniteWedgeCircles_oneDim_witness`, `IsUniversalFiniteTestObstructionGroup`, `UniversalGroupObstructionExists` |
| `FiniteDimSplitting.lean` | §5 (Theorem 5.3) | `mainResult_connected`, `mainResult`, `mainResult_sphere_witness`, `mainResult_disconnected_witness` |
| `FreeFundamentalGroup.lean` | §6 ($\pi_1(X, A)$, Exs. 6.2–6.6) | `IsFreeFundamentalBase`, `FreeRelPath`, `FreeFundamentalGroup`, `FreeFundamentalGroup.mulEquivOfSubset`, `FreeFundamentalGroup.mulEquivOfInterNonempty`, `FreeUniversalCover`, `FreeUniversalCover.freeUniversalCoverHomeomorph`, `printedFreeRelPathFormula_not_reflexive`, `freeFundamentalGroup_nondegenerate_witness` |
| `FreeHomotopyGroups.lean` | §6 ($\pi_n(X, A)$, Def. 6.7, Exs. 6.8–6.10, Cor. 6.11) | `IsFreeHomotopyBase`, `FreeRelCube`, `FreeHomotopyGroup`, `FreeHomotopyGroup.homotopyGroupMulEquiv`, `FreeHomotopyGroup.mulEquivOfSubset`, `FreeHomotopyGroup.mulEquivOfInterNonempty`, `printedHigherConnectivityInX_counterexample`, `freeHomotopyGroup_nondegenerate_witness` |

## Reusable `PaperLib` Modules Added

- `PaperLib/GroupTheory/SpecificGroups/ThompsonInfinitePresentation.lean`: infinite
  presentation of Thompson's group $F$, isomorphism with `ThompsonGroupFReal`, Freyd–Heller
  conjugacy reduction (Lemma L4), and infinitely generated free abelian subgroup.
- `PaperLib/AlgebraicTopology/Cellular/DimensionBound.lean`: cellular dimension vanishing of
  cellular/singular homology and CW complex universe-transfer helpers.
- `PaperLib/AlgebraicTopology/SemilocallySimplyConnected/CWComplex.lean`: local
  path-connectedness, semilocally simple connectedness, and singleton homotopy extension property
  for Hausdorff CW complexes.
- `PaperLib/Topology/CWComplex/MappingTelescope.lean`: Hausdorff CW complex structure,
  dimension bound $\dim(\mathrm{Tel}(\{f_n\})) \le \sup_n \dim(K_n) + 1$, and contractible base
  ray for bi-infinite mapping telescopes.
- `PaperLib/Topology/CWComplex/OneDimensional.lean`: homotopy equivalence of connected
  $1$-dimensional Hausdorff CW complexes with wedges of circles, freeness of $\pi_1$, and
  asphericity.
- `PaperLib/AlgebraicTopology/Homotopy/FiniteTestEquivalence.lean`: `IsFiniteCWTestIdentity`,
  `FiniteTestHomotopyEquivalenceConjecture` / `FiniteTestHomotopyEquivalenceConjectureUniv`,
  and proved finite-CW and $0$-dimensional cases.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2408.02785v2`), four
local printed discrepancies were identified, formally disproved on canonical carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and sharply repaired. Every
downstream claim in Sections 3–6, including Corollary 3.6, Lemma 3.7, Lemmas 4.1–4.2, Theorem 5.3,
Corollary 5.6, and the Section 6 isomorphism theorems, holds under the repaired statements.

1. **Printed exponent in Lemma 3.4 (`\label{GeneralConjugation}`, `main.tex:273–290`, `arXiv:2408.02785v2`)**:
   Given a group endomorphism $f : G \to G$ with $f^2(x) = x_0^{-1} f(x) x_0$ and
   $x_i = f^i(x_0)$, Lemma 3.4 prints $x_i^{-1} f^m(x) x_i = f^{m+i+1}(x)$ for $m > i$. Applying
   $f$ to the inductive hypothesis $x_i^{-1} f^m(x) x_i = f^{m+1}(x)$ gives
   $x_{i+1}^{-1} f^{m+1}(x) x_{i+1} = f^{m+2}(x) = f^{(m+1)+1}(x)$, so the right-hand exponent
   increases by $1$ rather than $i + 1$.
   - **Formal counterexample**:
     `Papers.arxiv_2408_02785.generalConjugation_printed_exponent_counterexample`
     (`Papers/arxiv_2408_02785/ThompsonAlgebra.lean`) verifies on Thompson's group
     `ThompsonGroupFReal` with its shift endomorphism and $x_0 = \gamma_0$ that for
     $i = 1 < 2 = m$ and $x = \gamma_0$,
     $x_1^{-1} f^2(\gamma_0) x_1 = \gamma_3 \ne \gamma_4 = f^{2+1+1}(\gamma_0)$.
   - **Sharp repair**: $x_i^{-1} f^m(x) x_i = f^{m+1}(x)$ for all $i < m$, proved in
     `Papers.arxiv_2408_02785.generalConjugation`.

2. **Printed exponent in Corollary 3.5 (`\label{SuperConjugation}`, `main.tex:292–303`, `arXiv:2408.02785v2`)**:
   Inheriting the exponent from Lemma 3.4, Corollary 3.5 prints
   $x_i^{-k} f^m(x) x_i^k = f^{m+(i+1)k}(x)$ for $m > i$ and $k \ge 1$. Iterating the repaired
   Lemma 3.4 $k$ times increases the exponent by $1$ at each step, yielding $f^{m+k}(x)$.
   - **Formal counterexample**:
     `Papers.arxiv_2408_02785.superConjugation_printed_exponent_counterexample`
     (`Papers/arxiv_2408_02785/ThompsonAlgebra.lean`) refutes the printed identity on
     `(ThompsonGroupFReal, shift, gamma 0)` at $i = 1 < 2 = m$, $k = 1$, $x = \gamma_0$.
   - **Sharp repair**: $x_i^{-k} f^m(x) x_i^k = f^{m+k}(x)$ for all $i < m$ and $k \in \mathbb{N}$,
     proved in `Papers.arxiv_2408_02785.superConjugation_nat` and
     `Papers.arxiv_2408_02785.superConjugation`. In Corollary 3.6, setting $n = k(i + 1)$ gives
     $x_i^{-n} f^n(x) x_i^n = f^{2n}(x)$ with $x_i^n = (x_i^k)^{i+1} \in \mathrm{im}(f^n)$, so
     `Papers.arxiv_2408_02785.basicIdempotentResult` and
     `Papers.arxiv_2408_02785.t1HellerFreyd` hold verbatim.

3. **Printed homotopy relation in Section 6 (`main.tex:495–503` and `main.tex:532–541`, `arXiv:2408.02785v2`)**:
   In the definition of $\pi_1(X, A)$, two maps $a, b : (I, \partial I) \to (X, A)$ are declared
   homotopic when there exist paths $u, v$ in $A$ joining $a(1)$ to $b(0)$ and $b(1)$ to $a(1)$
   such that $a * u * b * v$ is homotopic to $a$ relative to endpoints (and similarly for
   $\pi_n(X, A)$ at `main.tex:536–538`). For $A = \{x_0\}$, $u$ and $v$ are constant at $x_0$, so
   the printed condition reduces to $a * b \simeq a$, forcing $b \simeq \mathrm{const}$ and
   failing reflexivity whenever $[a] \ne 1$ in $\pi_1(X, x_0)$.
   - **Formal counterexample**:
     `Papers.arxiv_2408_02785.printedFreeRelPathFormula_not_reflexive`
     (`Papers/arxiv_2408_02785/FreeFundamentalGroup.lean`) proves on `X = Circle`, `A = {1}`
     that the literal printed relation `Papers.arxiv_2408_02785.PrintedRelPathHomotopic` is not
     reflexive on the generator `Circle.expLoop` (since degree $2 \ne 1$).
   - **Sharp repair**: Require paths $u$ in $A$ from $a(0)$ to $b(0)$ and $v$ in $A$ from $b(1)$
     to $a(1)$ such that $u * b * v \simeq a$ relative to endpoints
     (`Papers.arxiv_2408_02785.FreeRelPath.RelHomotopic`, proved equivalent to pair homotopy of
     maps $(I, \partial I) \to (X, A)$ in `FreeRelPath.relHomotopic_iff_homotopicWith`), and pair
     homotopy of maps $(I^n, \partial I^n) \to (X, A)$
     (`Papers.arxiv_2408_02785.FreeRelCube.RelHomotopic`) for $n \ge 2$.

4. **Ambient vs. subspace sphere connectivity in the definition of $\pi_n(X, A)$ (`main.tex:532–541`, `arXiv:2408.02785v2`)**:
   For $n > 1$, the definition of $\pi_n(X, A)$ assumes only that $A \subseteq X$ is non-empty
   and path-connected and that every continuous map $S^k \to A$ ($k \le n$) is null-homotopic in
   $X$, and then asserts (Exercise 6.10, `main.tex:551–554`) that
   $\pi_n(X, x_0) \to \pi_n(X, A)$ is an isomorphism. In the long exact sequence
   $\pi_n(A, x_0) \to \pi_n(X, x_0) \to \pi_n(X, A) \xrightarrow{\partial} \pi_{n-1}(A, x_0)$,
   triviality of $\partial$ requires $\pi_{n-1}(A, x_0) = 0$ (and $\pi_1(A, x_0) = 0$ to identify
   free and based relative homotopy classes), which is not implied by null-homotopy in the
   ambient space $X$.
   - **Formal counterexample**:
     `Papers.arxiv_2408_02785.printedHigherConnectivityInX_counterexample`
     (`Papers/arxiv_2408_02785/FreeHomotopyGroups.lean`) exhibits $n = 2$, $X = D^2$, and
     $A = \partial D^2 \cong S^1$: $A$ is path-connected, every map $S^k \to A$ is null-homotopic
     in contractible $D^2$, and $\pi_2(D^2, x_0)$ is trivial, yet the identity cube
     $(I^2, \partial I^2) \to (D^2, \partial D^2)$ is not pair-homotopic to a constant map.
   - **Sharp repair**: `Papers.arxiv_2408_02785.IsFreeHomotopyBase` requires $A$
     path-connected, every map $S^k \to A$ ($1 \le k < n$) null-homotopic in $A$, and every map
     $S^n \to A$ null-homotopic in $X$ (automatically satisfied by any contractible subset $A$,
     such as the base ray $R \cong \mathbb{R}$ of $\mathrm{Tel}(f)$). Under `IsFreeHomotopyBase`,
     Exercises 6.8–6.10 and Corollary 6.11 hold in full generality.
