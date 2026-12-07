# Schur Ultrafilters and Bohr Compactifications of Topological Groups (`arXiv:2409.07280`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Serhii Bardyla and Pavol Zlatoš, *Schur ultrafilters and Bohr
compactifications of topological groups* (`arXiv:2409.07280`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

Source formalized: Serhii Bardyla and Pavol Zlatoš, *Schur ultrafilters and Bohr compactifications
of topological groups*, `arXiv:2409.07280` (Israel Journal of Mathematics, DOI
`10.1007/s11856-026-2933-4`).

### 1. Missing freeness hypothesis in Corollary 3.11

- **Location**: `main.tex`, Section 3, Corollary
  (`\label{nice}`, lines 451–453).
- **Compiled statement**: "Let $u$ be a Schur ultrafilter on a commutative group $G$. Then for each
  $U \in u$ and $n \in \omega$ there exists $x \in U$ such that
  $|\{y \in U : x y \in U\}| > n$."
- **Note**: The preceding Proposition (`\label{finschur}`, lines 402–404) explicitly assumes
  that $u$ is a *free* Schur ultrafilter, whereas Corollary omits the freeness
  hypothesis. By Definition in Section 2 (lines 156–162), the principal identity ultrafilter
  $u = \mathrm{pure}(1_G)$ is a Schur ultrafilter on every group $G$ (for every $U \in u$ we have
  $1_G \in U$ and $1_G \cdot 1_G = 1_G \in U$). Taking the singleton neighborhood $U = \{1_G\} \in u$
  and $n = 1$, for every $x \in U$ one has $\{y \in U : x y \in U\} \subseteq \{1_G\}$, whose
  cardinality is $1 \not> 1$.
- **Formalized counterexample**:
  `Papers.arxiv_2409_07280.not_forall_isSchur_exists_mem_encard_mul_gt_multiplicative_int` in
  `Papers/arxiv_2409_07280/SchurCombinatorics.lean` exhibits $u = \mathrm{pure}(1)$ on the infinite
  commutative group `Multiplicative ℤ` with $U = \{1\} \in u$ and $n = 1$, proving
  $\neg \exists x \in U,\, 1 < |\{y \in U : x y \in U\}|$.
- **Formalization**:
  `Papers.arxiv_2409_07280.exists_mem_encard_mul_gt_of_commGroup` in
  `Papers/arxiv_2409_07280/SchurCombinatorics.lean` adds the intended hypothesis `hfree : u.IsFree`
  and proves the conclusion directly from Proposition.

## Source & Attribution

- **Title**: *Schur ultrafilters and Bohr compactifications of topological groups*
- **Author(s)**: Serhii Bardyla, Pavol Zlatoš
- **Copyright**: Copyright © 2026 Serhii Bardyla, Pavol Zlatoš (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07280 (`arXiv:2409.07280v2`); DOI: https://doi.org/10.1007/s11856-026-2933-4; Israel Journal of Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, open
problems, and separating constructions in `main.tex` under standard
Lean axioms. One minor hypothesis omission in the source statement of Corollary 3.11 (`\label{nice}`,
which omits the freeness assumption on the Schur ultrafilter) is documented with a compiling
counterexample and amended statement in `## Formalization Notes`.

Supporting reusable topology background proved under standard Lean axioms:

- `PaperLib/Topology/Algebra/Group/EllisContinuity.lean`: Elementary two-stage proof of Ellis's
  1957 continuity theorem (every weakly locally compact Hausdorff semitopological group is a
  topological group) via compact separate-to-joint oscillation and the extended right translation
  action on `OnePoint G`, together with sharpness examples for both the Hausdorff and local
  compactness hypotheses.

## Module Structure

- `Papers/arxiv_2409_07280.lean`: Umbrella module re-exporting all five paper modules.
- `Papers/arxiv_2409_07280/Defs.lean`: Section 2 — Stone–Čech ultrafilter monoid
  and right topological semigroup structure on `Ultrafilter G`, Ellis's idempotent theorem, Schur and infinitary Schur ultrafilters (`IsSchur`, `IsInfinitarySchur`),
  the identity-convergent ultrafilter semigroup `ultSet`, closed congruences $\Theta, \Xi, \Phi,
  \Psi$, canonical quotient homomorphism $\mathfrak{h}_\rho$, and
  definitions of Bohr compactifications (`IsBohrCompactification`), admissible right topological
  groups, chart groups (`IsChartGroup`), chart semigroups, and universal chartifications
  (`IsUniversalChartification`).
- `Papers/arxiv_2409_07280/SchurAlgebra.lean`: Section 3 — difference-set lemmas, six-way characterization of Schur ultrafilters, stability
  under inversion, Protasov's lemmas on $u u^{-1}$, $u^{-1} u$, and idempotent conjugates, subsemigroup and left-ideal structure on commutative groups, continuous homomorphic images into Hausdorff topological
  semigroups, closedness of $\mathrm{Sch}(G)$ and $\mathrm{Sch}^\infty(G)$, and nowhere-density of free Schur ultrafilters in $\beta G \setminus G$.
- `Papers/arxiv_2409_07280/SchurCombinatorics.lean`: Section 3 — Katětov's
  three-coloring theorem, Claim and Proposition
  on unbounded multiplier fibers of free Schur ultrafilters, amended Corollary
  with its principal-ultrafilter counterexample, countable weak P-point / P-point / selective
  ultrafilter hierarchy, Propositions with Claim, and Open Problems with their implication.
- `Papers/arxiv_2409_07280/BohrCompactification.lean`: Section 4 and Section 2
  Theorems — universal continuous homomorphic
  extensions to $\beta X_d$, quotient continuity and closed equivalence relations, group-congruence and chart-semigroup characterization,
  continuity of $\mathfrak{h}_\rho$, Ellis's continuity theorem, Bohr compactifications $(\beta G_d/\Psi, \mathfrak{h}_\Psi)$ and
  $(\beta G/\Xi, \mathfrak{h}_\Xi)$ together with equivalence to the Raikov completion of the Bohr
  topology on discrete abelian groups, and the characterization of compact topological groups via
  Schur-collapsing surjections.
- `Papers/arxiv_2409_07280/ChartGroups.lean`: Section 5 and Section 2 Theorems — universal chartifications
  $(\beta G_d/\Phi, \mathfrak{h}_\Phi)$ and $(\beta G/\Theta, \mathfrak{h}_\Theta)$, subgroup
  structure on $\Lambda(G)$, convergence of idempotent ultrafilters supported on $\Lambda(G)$ and of Schur ultrafilters on compact topological groups, the characterization of topological groups among chart groups via Schur
  ultrafilters, the explicit non-topological chart group `CantorChartGroup`, the resulting non-convergent Schur ultrafilter on $\Lambda(G)$, the strict
  separation $\Theta < \Xi$ (Proposition 5.4), and non-vacuity witnesses.
