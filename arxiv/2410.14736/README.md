# Pair Space in Classical Mechanics II. N-Body Central Configurations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Alon Drory, *Pair Space in Classical Mechanics II. N-Body Central Configurations* (`arXiv:2410.14736v1`) in Lean 4 inside `namespace Papers.arxiv_2410_14736`, reusing canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Alon Drory, *Pair Space in Classical Mechanics II. N-Body Central Configurations* (`arXiv:2410.14736v1`, `main.tex`). All three discrepancies are locally repairable without omitting any downstream theorem, and each item includes a formalized counterexample under standard Lean axioms alongside its corrected statement.

1. **Pairwise Newtonian potential sign (`main.tex:95`, Section 1)**
   - **Compiled statement**: Immediately after Eq. (`\ref{eqmotionJ:b}`), `main.tex:95` writes the Newtonian pair potential as
     $$v_{ij}(q_{ij}) = \frac{G M \mu_{ij}}{q_{ij}}$$
     (repulsive sign), and deduces Eq. (`\ref{newtonF}`), $\bm{F}_{ijk} = GM\left(\frac{\bm{q}_{ij}}{q_{ij}^3} + \frac{\bm{q}_{jk}}{q_{jk}^3} + \frac{\bm{q}_{ki}}{q_{ki}^3}\right)$.
   - **Note**: With $\bm{q}_{ij} = \bm{r}_i - \bm{r}_j$, differentiating $+G M \mu_{ij} / \|\bm{q}_{ij}\|$ gives gradient $-(G M \mu_{ij} / q_{ij}^3)\bm{q}_{ij}$, which yields $-\bm{F}_{ijk}$ in Eq. (`\ref{eqmotionJ:b}`), contradicting Eq. (`\ref{newtonF}`), the attractive energy Eq. (`\ref{energy}`), and Eq. (`\ref{motionqmn}`). The intended attractive Newtonian pair potential is $v_{ij}(q_{ij}) = -G M \mu_{ij} / q_{ij}$.
   - **Formalization**:
     - Counterexample: [`Papers.arxiv_2410_14736.erratum_repulsive_potential_sign_counterexample`](Papers/arxiv_2410_14736/PairSpace.lean) proves on a non-equilateral unit-mass three-body triangle that `repulsivePairPotential` produces `-pairNewtonianForceTriple ... ≠ pairNewtonianForceTriple ...`.
     - Repair: [`Papers.arxiv_2410_14736.pairNewtonianPotential`](Papers/arxiv_2410_14736/PairSpace.lean) and [`Papers.arxiv_2410_14736.pairNewtonianForceTriple_eq_gradient`](Papers/arxiv_2410_14736/PairSpace.lean).

2. **Matrix index in the four-body determinant equation (`main.tex:708`, Section 6)**
   - **Compiled statement**: Setting $N = 4$ and $j = 2$ (0-indexed `j = 1`) in `main.tex:692–703`, the derivation computes entries of $\Gamma^2_{\alpha\beta}$ and concludes at `main.tex:708` with
     $$0 = \det(\Gamma^3_{\alpha\beta}) = [A_{132}A_{412}A_{342} - A_{142}A_{312}A_{432}]\overline{Q}_{132}\overline{Q}_{412}\overline{Q}_{342}.$$
   - **Note**: The superscript $\Gamma^3$ (0-indexed `j = 2`) is a typographical index shift for $\Gamma^2$ (0-indexed `j = 1`). The determinant of $\Gamma^3_{\alpha\beta}$ instead multiplies the entries with last index $3$ (`j = 2`) rather than the `j = 1` projected cross-product factors $\overline{Q}_{132}\overline{Q}_{412}\overline{Q}_{342}$.
   - **Formalization**:
     - Counterexample: [`Papers.arxiv_2410_14736.erratum_gamma3_vs_gamma2_counterexample`](Papers/arxiv_2410_14736/MassIndependentRelations.lean) constructs an explicit collision-free non-collinear four-body configuration (with no three bodies collinear) and $\bm{h} = (0, 0, 1)$ for which `(gammaMatrix (pairPos r) h 2).det` differs from `dziobekRel₁ (pairPos r) * (projectedPairCross (pairPos r) h 0 2 1 * projectedPairCross (pairPos r) h 3 0 1 * projectedPairCross (pairPos r) h 2 3 1)`.
     - Repair: [`Papers.arxiv_2410_14736.det_gammaMatrix_one_eq`](Papers/arxiv_2410_14736/MassIndependentRelations.lean) proves the exact factorization for $\det(\Gamma^2_{\alpha\beta})$ (`j = 1`), alongside `det_gammaMatrix_zero_eq`, `det_gammaMatrix_two_eq`, and `det_gammaMatrix_three_eq`.

3. **Equivalence of the four four-body Dziobek equations (`main.tex:726`, Section 6)**
   - **Compiled statement**: Following Eqs. (`\ref{dziobek:a}`–`\ref{dziobek:d}`) at `main.tex:719–722`, line `726` states that Eq. (`\ref{dziobek:b}`) is equivalent to Dziobek's classical relation, "but here we have obtained three additional new ones."
   - **Note**: Using the pair-distance symmetry $q_{ab} = q_{ba}$ (i.e., `‖q a b‖ = ‖q b a‖`), the four trilinear expressions (`\ref{dziobek:a}`–`\ref{dziobek:d}`) are algebraically equal up to sign: writing `dziobekRel₀`–`dziobekRel₃` for Eqs. (`\ref{dziobek:a}`–`\ref{dziobek:d}`),
     `dziobekRel₀ q = dziobekRel₁ q`, `dziobekRel₂ q = -dziobekRel₁ q`, and `dziobekRel₃ q = dziobekRel₁ q`.
     Consequently, all four equations vanish on the exact same four-body configurations and do not impose independent geometric restrictions beyond Eq. (`\ref{dziobek:b}`).
   - **Formalization**:
     - Counterexample / equivalence: [`Papers.arxiv_2410_14736.dziobek_relations_algebraic_equivalence`](Papers/arxiv_2410_14736/MassIndependentRelations.lean) and [`Papers.arxiv_2410_14736.dziobek_relations_iff_dziobekRel₁`](Papers/arxiv_2410_14736/MassIndependentRelations.lean).
     - Necessary conditions preserved: [`Papers.arxiv_2410_14736.dziobek_relations_of_isCentralConfig`](Papers/arxiv_2410_14736/MassIndependentRelations.lean) still proves all four vanishing relations for every non-collinear positive-mass four-body central configuration.

## Source & Attribution

- **Title**: *Pair Space in Classical Mechanics II. N-Body Central Configurations*
- **Author(s)**: Alon Drory
- **Copyright**: Copyright © 2024 Alon Drory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14736 (`arXiv:2410.14736v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical sections (Sections 1–7) and results of `main.tex` (`arXiv:2410.14736v1`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or open-conjecture hypotheses.

Three minor discrepancies discovered in the compiled source (potential sign at `main.tex:95`, matrix index $\Gamma^3$ vs. $\Gamma^2$ at `main.tex:708`, and redundancy among the four four-body Dziobek equations claimed at `main.tex:726`) are documented alongside formalized counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Overview

| Module | Paper Section(s) | Key Content |
|:--- |:--- |:--- |
| [Papers/arxiv_2410_14736.lean](Papers/arxiv_2410_14736/) | Root export | Exports all six submodules for `Papers.arxiv_2410_14736` |
| [PairSpace.lean](Papers/arxiv_2410_14736/PairSpace.lean) | Sec. 1, Sec. 2 multiplier reduction | Pair coordinates `pairPos`, reduced masses `pairMass` / `tripleMass`, `IsRealizablePairConfig`, `barycentricLift`, `pairKineticEnergy`, `pairLagrangian`, `pairConstraintForce`, `pairNewtonianForceTriple_eq_gradient`, and Note 1 (`erratum_repulsive_potential_sign_counterexample`) |
| [PairConservation.lean](Papers/arxiv_2410_14736/PairConservation.lean) | Sec. 1–2 EOM & conservation | `IsNewtonianSolutionWithGOn`, `isNewtonianSolutionWithGOn_iff_pairMotion`, `totalPairEnergy` & conservation, `totalPairAngularMomentum` & conservation, and `pairAngularMomentum_const_iff_cross_pairConstraintForce_zero` |
| [CentralCharacterization.lean](Papers/arxiv_2410_14736/CentralCharacterization.lean) | Sec. 4 & Sec. 7 (`\label{sec:central}`, Summary) | Propositions 1–4 (`pairLambda_all_eq_or_collinear`, `pairAngularMomentum_const_of_isCentralConfig`, `isCentralConfig_of_pairAngularMomentum_const_of_not_collinear`, `isCentralConfig_of_collinear_not_remainsOnFixedLine`, `remainsOnFixedLine_or_isCentralConfig_of_pairAngularMomentum_const`), `isCentralConfig_iff_cceq_of_not_collinear`, regular simplex witnesses (`N = 3, 4`) & `N = 5` impossibility, `RemainsOnFixedLine`, main dichotomy `isCentralConfig_iff_pairAngularMomentum_const_of_not_remainsOnFixedLine`, and circular two-body witness |
| [ThreeBodyCollinear.lean](Papers/arxiv_2410_14736/ThreeBodyCollinear.lean) | Sec. 3 | `IsSequentialCollinear`, `threeBodyCollinear_ratio_eq`, Euler collinear function `eulerCollinearFn`, central-config equivalence `isCentralConfig_fin_three_collinear_iff`, monotonicity & boundary limits, unique root, quintic `eulerQuinticPoly`, reciprocal quartics `tauQuartic` / `sigmaQuartic`, all four bounds (`threeBodyCollinear_bound_one`–`four`), and unit-mass check |
| [NBodyCollinearBounds.lean](Papers/arxiv_2410_14736/NBodyCollinearBounds.lean) | Sec. 5 | `collinearRatio`, `collinearTripleFactor`, central-config ratio equations, Sec. 5.1 line-length collapse (`collinearEndFn`, `nBodyCollinear_length_bound_one`–`three`), Sec. 5.2 contraction onto body 3 (`collinearInnerFn`, `nBodyCollinear_alpha_bound_one`–`three`), and Moulton-lifted $N = 4$ non-vacuity witness |
| [MassIndependentRelations.lean](Papers/arxiv_2410_14736/MassIndependentRelations.lean) | Sec. 6 | `mutualInvCubeDiff`, `pairCross`, `projectedPairCross`, `gammaMatrix`, `det_gammaMatrix_eq_zero_of_isCentralConfig`, $N = 3$ Lagrange equilateral recovery, $N = 4$ Dziobek relations (`dziobekRel₀`–`dziobekRel₃`), determinant factorizations, Formalization notes 2–3 (`erratum_gamma3_vs_gamma2_counterexample`, `dziobek_relations_algebraic_equivalence`), regular tetrahedron witness, and square non-sufficiency witness |

## Build

```bash
lake build
```
