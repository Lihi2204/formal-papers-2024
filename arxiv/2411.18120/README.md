# One Can Hear a Discrete Rectangular Torus (`arXiv:2411.18120v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova, *"One can hear a discrete rectangular torus"* (`arXiv:2411.18120v1`), proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that two discrete rectangular tori have the same combinatorial Laplacian spectrum if and only if they are isomorphic as multigraphs.

## Source & Attribution

- **Title**: *One can hear a discrete rectangular torus*
- **Author(s)**: A. D. Mednykh, I. A. Mednykh, G. K. Sokolova
- **Copyright**: © 2024 Mednykh, A.D., Mednykh I.A., Sokolova G.K.
- **Source**: https://arxiv.org/abs/2411.18120 (`arXiv:2411.18120v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2411.18120v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms:

- **Cyclic multigraphs and primeness (`CycleGraph.lean`)**: Defines the `2`-regular cyclic multigraph `C_m` (`cycleMultigraph m`) for `m ≥ 2` (which agrees with `SimpleGraph.cycleGraph m` for `m ≥ 3` via `cycleMultigraphIsoSimpleCycle` and is the `2`-vertex, `2`-edge cyclic multigraph for `m = 2`), proves looplessness, connectedness, `2`-regularity, `C₄ ≃g K₂ □ K₂`, primeness of `C_m` for every `m ≥ 2` with `m ≠ 4`, and non-primeness of `C₄`.
- **Sabidussi--Vizing unique factorization & canonical torus representation (`DiscreteTorus.lean`)**: Exports the Sabidussi--Vizing existence and unique prime factorization theorem for finite connected loopless multigraphs (`sabidussi_vizing_theorem`), defines discrete rectangular tori `T_{m₁,...,m_p} = C_{m₁} □ ... □ C_{m_p}` (`discreteTorus`, `IsDiscreteTorus`), and proves existence and uniqueness of the sorted representation `1 < m₁ ≤ ... ≤ m_p` (`existsUnique_sorted_discreteTorus_params`).
- **Cyclic Laplacian spectrum & Fiedler value (`CycleSpectrum.lean`)**: Computes the action `(L(C_m) x)_v = 2 x_v - x_{v+1} - x_{v-1}`, constructs an explicit real trigonometric orthonormal eigenbasis (`cycleEigenBasis`) via `ZMod` character orthogonality, factors the Laplacian characteristic polynomial over `{4 sin²(π j / m) : j ∈ Fin m}`, and proves `a(C_m) = 4 sin²(π / m)`.
- **Heat-kernel theta series & discrete torus spectrum (`TorusSpectrum.lean`)**: Formalizes the theta-function characterization of isospectrality (Lemma 1), proves that the Laplacian of a Cartesian box product `G₁ □ G₂` acts as the Kronecker sum `L(G₁) ⊗ I + I ⊗ L(G₂)`, deduces `Θ_{G₁ □ G₂}(t) = Θ_{G₁}(t) Θ_{G₂}(t)` (Lemma 2) and Fiedler's product law `a(G₁ □ G₂) = min(a(G₁), a(G₂))`, and derives `a(T_{m₁,...,m_p}) = 4 sin²(π / m_p)` for `1 < m₁ ≤ ... ≤ m_p`.
- **Dimension recovery & spectral rigidity (`MainResults.lean`)**: Proves that isospectral discrete rectangular tori have the same dimension (Proposition 1) and are isomorphic if and only if they are isospectral (Theorem 2), alongside concrete non-vacuity and sharpness checks (`T_{2,3} ≃g T_{3,2}` and `T_{2,6} ≄g T_{3,4}`).

## Section-to-Module Mapping

| Source Section / Item | Lean 4 Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Laplacian & Isospectrality) | `TorusSpectrum.lean` | `lapMatrix_eq_degMatrix_sub_adjMatrix`, `Graph.lapMatrix`, `Graph.laplacianPoly`, `Graph.Isospectral`, `Graph.algebraicConnectivity` |
| Section 2.2 (Sabidussi--Vizing Theorem) | `DiscreteTorus.lean` | `sabidussi_vizing_theorem`, `sabidussi_vizing_indexed` |
| Section 2.3, Lemma 1 | `TorusSpectrum.lean` | `isospectral_iff_thetaSeries_eq` |
| Section 2.3, Lemma 2 | `TorusSpectrum.lean` | `boxProd_kronSum`, `thetaSeries_boxProd` |
| Section 2.4 (Cyclic graphs & Discrete tori) | `CycleGraph.lean`, `DiscreteTorus.lean` | `cycleMultigraph`, `isPrime_cycleMultigraph`, `discreteTorus`, `IsDiscreteTorus` |
| Section 2.4, Unlabelled Lemma (Canonical form) | `DiscreteTorus.lean` | `exists_sorted_discreteTorus_iso`, `unique_sorted_discreteTorus_dim`, `unique_sorted_discreteTorus_params`, `existsUnique_sorted_discreteTorus_of_dim`, `existsUnique_sorted_discreteTorus_params` |
| Section 2.5 (Spectrum of `C_m` and `T_{m₁,...,m_p}`) | `CycleSpectrum.lean`, `TorusSpectrum.lean` | `charpoly_cycleMultigraph`, `laplacianPoly_cycleMultigraph`, `algebraicConnectivity_cycleMultigraph`, `charpoly_discreteTorus`, `laplacianPoly_discreteTorus`, `thetaSeries_discreteTorus`, `algebraicConnectivity_discreteTorus_succ` |
| Section 2.6, Proposition 1 | `MainResults.lean` | `dim_eq_of_isospectral_discreteTorus`, `dim_eq_of_isospectral_discreteTorus_unsorted` |
| Section 3, Theorem 2 | `MainResults.lean` | `discreteTorus_isospectral_iff_iso`, `isDiscreteTorus_isospectral_iff_iso` |
