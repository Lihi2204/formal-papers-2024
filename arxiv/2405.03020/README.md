# Non-cyclicity and polynomials in Dirichlet-type spaces of the unit ball (`arXiv:2405.03020v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitrios Vavitsas and Konstantinos Zarvalis, *"Non-cyclicity and polynomials in Dirichlet-type spaces of the unit ball"* (`arXiv:2405.03020v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No substantive adjustments or divergences from the source preprint.

Source: Dimitrios Vavitsas and Konstantinos Zarvalis, *"Non-cyclicity and polynomials in Dirichlet-type spaces of the unit ball"*, `arXiv:2405.03020v1`.

Note that in `Papers.arxiv_2405_03020.HasMaxBoundarySubmanifoldDim` (used in `VavitsasZarvalisConjecture` and `theorem_non_cyclicity`), "real submanifold of $\mathbb{R}^{2n}$" is formalized as `RealAlgebraic.IsNashSubmanifold`, clarifying the submanifold class in the semi-algebraic setting, and `VavitsasZarvalisConjecture` is defined purely as a `Prop` rather than assumed as an axiom.

## Source & Attribution

- **Title**: *Non-cyclicity and polynomials in Dirichlet-type spaces of the unit ball*
- **Author(s)**: Dimitrios Vavitsas, Konstantinos Zarvalis
- **Copyright**: Copyright © 2024 Dimitrios Vavitsas, Konstantinos Zarvalis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03020v1 (`arXiv:2405.03020v1`); DOI: https://doi.org/10.1112/blms.13176; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate results, propositions, theorems, and model-polynomial constructions in `arXiv:2405.03020v1`, together with a formal `Prop` statement of the authors' open cyclicity conjecture:

1. **Boundary zero decomposition (Theorem 1)**:
   For any multivariate polynomial $p \in \mathbb{C}[z_1, \dots, z_n]$ zero-free on the open unit ball $\mathbb{B}_n$, the boundary zero set $\mathcal{Z}(p) \cap \mathbb{S}_n$ is cut out in real coordinates $\mathbb{R}^{2n}$ by $\mathrm{Re}\,p = 0$, $\mathrm{Im}\,p = 0$, and $\|z\|^2 - 1 = 0$, hence is semialgebraic. Cylindrical algebraic Nash cell decomposition together with ball-algebra $(Z)$-set / $(PI)$-set complex-tangentiality and Rudin's dimension bound decomposes $\mathcal{Z}(p) \cap \mathbb{S}_n$ into finitely many pairwise-disjoint Nash submanifolds $M_i \subseteq \mathbb{R}^{2n}$ of real dimensions $m_i \le n - 1$, each Nash diffeomorphic to $(-1, 1)^{m_i}$ via a real-analytic, complex-tangential parameterization (`Papers.arxiv_2405_03020.theorem_zeroset`).
2. **Capacity invariance under complex-tangential Nash diffeomorphisms (Proposition 2)**:
   For Nash submanifolds $M, N \subseteq \mathbb{S}_n$ parameterized by complex-tangential Nash diffeomorphisms $\Phi : (-1, 1)^m \to M$ and $\Psi : (-1, 1)^m \to N$ ($1 \le m \le n - 1$) and any $\alpha \in (0, n]$, positivity of the anisotropic Riesz $\alpha$-capacity satisfies $\mathrm{cap}_\alpha(M) > 0 \iff \mathrm{cap}_\alpha(N) > 0$ (`Papers.arxiv_2405_03020.proposition_riesz_invariance`).
3. **Model polynomials, open conjecture, and non-cyclicity (Theorem 3)**:
   For $2 \le m \le n$, the model polynomial $\pi_m(z_1, \dots, z_n) = 1 - m^{m/2} z_1 \cdots z_m$ is zero-free on $\mathbb{B}_n$, contains an $(m - 1)$-dimensional complex-tangential Nash cell in $\mathcal{Z}(\pi_m) \cap \mathbb{S}_n$, and satisfies $\mathrm{cap}_\alpha(\mathcal{Z}(\pi_m) \cap \mathbb{S}_n) > 0$ whenever $\alpha > \frac{2n - (m - 1)}{2}$. Combining capacity invariance with the reproducing-kernel finite-energy non-cyclicity criterion proves that any ball-zero-free polynomial $p \in \mathbb{C}[z_1, \dots, z_n]$ whose boundary zero locus contains a real Nash submanifold of dimension $m - 1$ ($2 \le m \le n$) and none of higher dimension fails to be cyclic in $D_\alpha(\mathbb{B}_n)$ for all $\alpha > \frac{2n - (m - 1)}{2}$ (`Papers.arxiv_2405_03020.theorem_non_cyclicity`).

## Module Map

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1.2–1.3 (Theorem 1), Section 2.2–2.3 | `Papers/arxiv_2405_03020/BoundaryZeroes.lean` | `zeroSet`, `boundaryZeroSet`, `IsZeroFreeOnBall`, `rePoly`, `imPoly`, `spherePoly`, `isSemialgebraic_boundaryZeroSet`, `boundaryZeroSet_nash_cell_properties`, `theorem_zeroset`, `theorem_zeroset_finite_of_dim_zero` |
| Section 1.3 (Proposition 2), Section 3.1–3.2 | `Papers/arxiv_2405_03020/RieszInvariance.lean` | `closedCube`, `exists_pos_anisotropic_lower_bound_on_closedCube`, `exists_pos_anisotropic_upper_bound_on_closedCube`, `rieszSphereCap_pos_of_complexTangential_nashDiffeo`, `proposition_riesz_invariance` |
| Section 1.3 (Conjecture, Theorem 3), Section 3.3 | `Papers/arxiv_2405_03020/NonCyclicity.lean` | `not_isCyclic_of_not_isZeroFreeOnBall`, `modelPoly`, `isZeroFreeOnBall_modelPoly`, `modelCellMap`, `rieszSphereCap_modelCell_pos`, `HasMaxBoundarySubmanifoldDim`, `VavitsasZarvalisConjecture`, `theorem_non_cyclicity` |
| Root export | `Papers/arxiv_2405_03020.lean` | Re-exports `BoundaryZeroes`, `RieszInvariance`, and `NonCyclicity` |

### Supporting `PaperLib` Modules

- `PaperLib.Analysis.SeveralComplexVariables.UnitBall.BoundaryZeroSet`: ball algebra $A(\mathbb{B}_n)$, $(Z)$-sets, $(PI)$-sets, heredity, and real-analytic boundary-zero complex tangentiality.
- `PaperLib.Analysis.SeveralComplexVariables.UnitBall.ComplexTangential`: complex-tangential $C^1$ curves and maps, curve characterization, and Rudin's dimension bound $m \le n - 1$.
- `PaperLib.Analysis.SeveralComplexVariables.UnitBall.RieszCapacity`: anisotropic Korányi pseudodistance, Riesz $\alpha$-kernel, energy, capacity, and lower anisotropic distortion transfer.
- `PaperLib.Analysis.SeveralComplexVariables.UnitBall.DirichletSpace`: weighted Dirichlet-type Hilbert spaces $D_\alpha(\mathbb{B}_n)$, shifts, polynomial multipliers, cyclicity, and reproducing-kernel non-cyclicity criteria.
- `PaperLib.Geometry.RealAlgebraic.CellDecomposition`: Nash submanifolds, Nash diffeomorphisms, and open-hypercube semialgebraic cell decomposition.
