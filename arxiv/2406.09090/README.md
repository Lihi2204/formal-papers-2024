# Potential Systems with Singular $\phi$-Laplacian (`arXiv:2406.09090v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petru Jebelean, *Potential systems with singular $\phi$-Laplacian* (`arXiv:2406.09090v2`, `main.tex`). All definitions, intermediate propositions, main theorems, corollaries, remarks, and concrete examples are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Potential systems with singular $\Phi$-Laplacian*
- **Author(s)**: Petru Jebelean
- **Copyright**: Copyright © 2025 Petru Jebelean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09090 (`arXiv:2406.09090v2`); DOI: https://doi.org/10.1142/s0219199725500415; *Communications in Contemporary Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Coverage**: Covers all compiled mathematical definitions, propositions, theorems, corollaries, remarks, concrete examples, and Appendix `(A.1)`–`(A.2)` in `main.tex` (lines 1–1073).

## Module Map

- [`Papers/arxiv-2406.09090.lean`](Papers/arxiv_2406_09090/): Top-level module re-exporting all formalization leaves.
- [`Papers/arxiv-2406.09090/Defs.lean`](Papers/arxiv_2406_09090/Defs.lean): Euclidean state space $\mathbb{R}^N$, product endpoint space $\mathbb{R}^N \times \mathbb{R}^N$, path space $C([0, T]; \mathbb{R}^N)$, strip and cone geometry ($D_\sigma$, $\overline{D}_\sigma$, $S_\sigma$, $d_N^1$, $d_N^2$, $\Pi_i$, $\mathrm{cone}$), standing hypotheses $(H_\Phi)$, $(H_F)$, $(H_j)$, and Legendre–Fenchel conjugate $\Phi^*$.
- [`Papers/arxiv-2406.09090/PrototypesAndSolutions.lean`](Papers/arxiv_2406_09090/PrototypesAndSolutions.lean): Relativistic $\phi$-Laplacian prototype $\mathcal{R}$, classical boundary subdifferential specializations (Dirichlet, Neumann, periodic, antiperiodic, normal-cone), classical solution predicates for the homogeneous, forced, and auxiliary problems, and the endpoint strip bound $(u(0), u(T)) \in D_{Ta}$.
- [`Papers/arxiv-2406.09090/AuxiliarySolvers.lean`](Papers/arxiv_2406_09090/AuxiliarySolvers.lean): Integration-by-parts uniqueness for $[\mathcal{P}_\gamma(h)]$ (Proposition 2.1, Remark 2.2) and existence/uniqueness for the auxiliary Dirichlet problem $(\mathcal{D}_{x, y})$ and Neumann problem $(\mathcal{N}_{x, y})$ (Proposition 2.3, Remark 2.4).
- [`Papers/arxiv-2406.09090/AuxiliaryProblem.lean`](Papers/arxiv_2406_09090/AuxiliaryProblem.lean): Continuity of Neumann endpoint traces (Proposition 2.5), maximal monotonicity and coercivity of the Dirichlet-to-Neumann operator $\theta$ on $D_{Ta}$ (Proposition 2.6, Remark 2.7), and existence and uniqueness for $[\mathcal{P}_\gamma(h)]$ (Theorem 2.8, Remark 2.9).
- [`Papers/arxiv-2406.09090/AdmissibleAction.lean`](Papers/arxiv_2406_09090/AdmissibleAction.lean): Admissible $W^{1,\infty}$ ball $\mathcal{K} = \{v \in W^{1,\infty} : \|v'\|_{L^\infty} \le a\}$, oscillatory bound $\|\tilde{v}\|_\infty \le T\sqrt{N}a$, and properness, convexity, and lower semicontinuity of the singular kinetic action functional $\Psi$.
- [`Papers/arxiv-2406.09090/VariationalFunctional.lean`](Papers/arxiv_2406_09090/VariationalFunctional.lean): Boundary functional $J(v) = j(v(0), v(T))$ and effective domain identity $D(\Psi + J)$, $C^1$ potential functional $\mathcal{F}(v) = -\int_0^T F(t, v)\,dt$, and the Szulkin energy functional $\mathcal{E} = \Psi + J + \mathcal{F}$.
- [`Papers/arxiv-2406.09090/VariationalApproach.lean`](Papers/arxiv_2406_09090/VariationalApproach.lean): Variational inequality and unique global minimization characterization of $[\mathcal{P}_{\partial j}(h)]$ (Proposition 3.1) and proof that every Szulkin critical point of $\mathcal{E}$ solves the boundary-value problem (Theorem 3.2).
- [`Papers/arxiv-2406.09090/StripSteklov.lean`](Papers/arxiv_2406_09090/StripSteklov.lean): Normal cone to $\overline{D}_\sigma$ (Appendix `(A.1)`–`(A.2)`), Arzelà–Ascoli sequential compactness in $\mathcal{K}$, Szulkin critical-point and Palais–Smale bridge lemmas, conical-hull and linear boundary condition identities (Remark 4.3), and strip–Steklov boundary condition characterization (Proposition 4.7).
- [`Papers/arxiv-2406.09090/MinimumEnergy.lean`](Papers/arxiv_2406_09090/MinimumEnergy.lean): First eigenvalue-like constant $\lambda_1(a, j)$ and universal existence (Theorem 4.1, Corollary 4.2, Remark 4.3), bounded-mean reduction (Theorem 4.4, Corollary 4.5), periodic potential systems (Corollary 4.6, Example 4.8), and anti-coercive Ahmad–Lazer–Paul systems (Corollary 4.9, Example 4.10).
- [`Papers/arxiv-2406.09090/SaddlePointSolutions.lean`](Papers/arxiv_2406_09090/SaddlePointSolutions.lean): Sequential compactness in $\mathcal{K}$ under bounded averages (Proposition 4.11), mean-value projection $C([0, T]; \mathbb{R}^N) = \mathbb{R}^N \oplus \widetilde{C}$, saddle-point existence under semi-coercivity (Theorem 4.12, Example 4.13), and existence under uniform coercivity without gradient bounds (Theorem 4.15, formalized as `thm_4_14_talpcoerc*`).
- [`Papers/arxiv-2406.09090/RelativisticWitnesses.lean`](Papers/arxiv_2406_09090/RelativisticWitnesses.lean): Concrete instantiations of the main existence theorems on the relativistic $\phi$-Laplacian $\mathcal{R}$ verifying joint satisfiability of all hypotheses.
- [Formalization Notes](#formalization-notes): Source verification record.

## Formalization Notes

All 17 target statements in `main.tex` (along with remarks, concrete examples, and Appendix `(A.1)`–`(A.2)`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with exact counter alignment and no undisclosed substantive adjustments.
