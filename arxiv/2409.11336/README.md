# Flat bands in tight-binding lattices with anisotropic potentials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Arindam Mallick and Alexei Andreanov, *Flat bands in tight-binding lattices with anisotropic potentials* (`arXiv:2409.11336v2`; Phys. Rev. B 111, 014201, 2025).

## Formalization Notes

1. **Missing $2\pi$ factor in the Aubry–André potential of Eq. `(B1)` (`eq:eigen_2d_AA`)**
   - **Location**: Appendix B (`app:transition_deriv`), Eq. `(B1)` (`eq:eigen_2d_AA`, line 674 of `aa_fb_2_Jan_2025.tex` in `arXiv:2409.11336v2`).
   - **Note**: Eq. `(B1)` writes the onsite Aubry–André potential as $\lambda \sin(\beta z)$, omitting the factor of $2\pi$ present in Eq. `(17)` (`eq:1D_sin_aa`, line 332: $V(z) = \lambda \sin(2\pi\beta z)$) and required by the modified Fourier transformation in Eq. `(B2)` (`eq:app_fourier`, line 682: $\sum_m g_m e^{2\pi i m \beta z} i^m e^{i m k / 2}$) to produce the dual onsite term $4\cos(k/2)\sin(2\pi m\beta) g_m$ in Eq. `(B4)`, leading to the self-dual transition condition in Eq. `(B5)` (`eq:app_aa_trans`).
   - **Counterexample**: For $\beta = 1$, $\lambda = 1$, and $z = 1$, Eq. `(B1)` evaluates to $\lambda \sin(\beta z) = \sin(1) \neq 0$, whereas Eq. `(17)` evaluates to $\lambda \sin(2\pi\beta z) = \sin(2\pi) = 0$. Formalized in `Papers.arxiv_2409_11336.eq_eigen_2d_AA_missing_two_pi_counterexample` (`Papers/arxiv_2409_11336/PotentialsAndDuality.lean`).
   - **Formalization**: Using $V(z) = \lambda \sin(2\pi\beta z)$ from Eq. `(17)` in `aaBloch11Op`, the modified Fourier transformation (`modifiedFourier`) intertwines `aaBloch11Op` and `aaDual11Op` identically in `Papers.arxiv_2409_11336.aaBloch11Op_modifiedFourier`.

## Source & Attribution

- **Title**: *Flat bands in tight-binding lattices with anisotropic potentials*
- **Author(s)**: Arindam Mallick, Alexei Andreanov
- **Copyright**: Copyright © 2025 Arindam Mallick, Alexei Andreanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11336 (`arXiv:2409.11336v2`); DOI: https://doi.org/10.1103/PhysRevB.111.014201; Physical Review B 111, 014201 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems and lemmas in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Analytical scope**: Covers every analytical definition, construction, equation, proposition, symmetry characterization, lattice realization, no-go theorem, participation-entropy bound, and duality transformation in Sections II–V and Appendices A–B of `aa_fb_2_Jan_2025.tex` (`arXiv:2409.11336v2`).
- **Open conjecture**: The absence of compact localized states (CLS) at $E = 0$ in anti-$\mathcal{PT}$ symmetric flat bands with non-constant anisotropic potentials (discussed in Sections IV and V) is formalized as the explicit `Prop` predicate `Papers.arxiv_2409_11336.NoCompactLocalizedStatesConjecture` rather than assumed as an axiom.
- **Numerical figures**: Finite-size diagonalization plots in Section IV (Figs. 2–5) are empirical illustrations rather than mathematical theorems; their theoretical counterparts—the exact participation entropy bounds $0 \le \mathcal{S}(\psi) \le \ln L$ and the Aubry–André mobility-edge duality $k_c = 2\arccos(\lambda/4)$—are proved analytically.

## Module Map

All declarations live inside `namespace Papers.arxiv_2409_11336` and are re-exported by [`Papers/arxiv_2409_11336.lean`](Papers/arxiv_2409_11336/):

1. [`BravaisModel.lean`](Papers/arxiv_2409_11336/BravaisModel.lean) (Section II, Eqs. (1)–(3); Section III, Eq. (4); Section III.A, Eqs. (10), (13); Appendix A, Eqs. (A1)–(A5)):
   - Longitudinal coordinate $z = \alpha \cdot n$ (`zCoord`), unimodular basis change (`UnimodularFrame`, `unimodularFrameTwo`, `frameSquare11`, `frameSquare31`), Hermitian Bravais tight-binding operator `bravaisHamiltonianOp`, parity $\mathcal{P}$ (`parityOp`), time reversal $\mathcal{T}$ (`timeReversalOp`), anti-$\mathcal{PT}$ operator (`antiPTOp`), odd longitudinal slab `SlabIndex M` of size $L = 2M + 1$, plane-wave reduction (`bravaisHamiltonianOp_planeWave`), and the longitudinal Bloch matrix `blochMatrix`.
2. [`AntiPTFlatBand.lean`](Papers/arxiv_2409_11336/AntiPTFlatBand.lean) (Section III, Eqs. (5)–(8); Appendix A, Eq. (A6)):
   - Necessary and sufficient conditions for anti-$\mathcal{PT}$ anticommutation $\{\mathcal{H}, \mathcal{PT}\} = 0$ (`antiPT_anticommute_iff`), the zero-equipotential-hopping rule (`no_equipotential_hopping`), Hermiticity (`blochMatrix_isHermitian`), anti-$\mathcal{PT}$ conjugation (`blochMatrix_antiPT_conj`), $E \leftrightarrow -E$ eigenvalue pairing (`blochMatrix_eigenpair_neg`), odd slab cardinality `card_slabIndex_odd`, vanishing determinant (`blochMatrix_det_eq_zero`), and the exact $E(\mathbf{k}) = 0$ flat-band theorem (`exists_zero_eigenvalue_blochMatrix`, `exists_zero_mode_blochMatrix`).
3. [`LatticeExamples.lean`](Papers/arxiv_2409_11336/LatticeExamples.lean) (Section III.A, Eqs. (9)–(15); Appendix A.1, Eqs. (A7)–(A10)):
   - Nearest-neighbor square lattice (`squareNNVectors`, `squareNNHopping`), anti-$\mathcal{PT}$ flat bands for $(1, 1)$ and $(3, 1)$ potential directions (`flatBand_square_11`, `flatBand_square_31`), vanishing of the hopping matrix at $k = \pm \pi$ for $(1, 1)$ (`blochMatrix11_at_pi_diagonal`, `blochMatrix11_at_neg_pi_diagonal`), the $(2, 1)$ obstruction (`square_21_nn_hopping_even`), and the triangular-lattice no-go theorem (`triangular_no_antiPT_direction`).
4. [`PotentialsAndDuality.lean`](Papers/arxiv_2409_11336/PotentialsAndDuality.lean) (Sections IV–V, Eqs. (16)–(20); Appendix B, Eqs. (B1)–(B6)):
   - Aubry–André (`aaPotential`), inverse-tangent (`arctanPotential`), and unbounded odd quadratic (`oddQuadPotential`) potentials and their flat bands (`flatBand_square_aa`, `flatBand_square_arctan`, `flatBand_square_oddQuad`); participation entropy (`participationEntropy`) with single-site, uniform, and general bounds (`participationEntropy_bounds`); `IsCompactLocalizedState` and `NoCompactLocalizedStatesConjecture`; and the exact modified Fourier duality (`modifiedFourier`, `aaBloch11Op_modifiedFourier`, `aa_mobility_edge_momentum`).
