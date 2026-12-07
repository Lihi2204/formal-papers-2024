# Discrete Quantum Unique Ergodicity for Circulant Graphs (`arXiv:2411.09028v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jon Harrison and Clare Pruss, *"Circulant graphs as an example of
discrete quantum unique ergodicity"* (`arXiv:2411.09028v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Circulant graphs as an example of discrete quantum unique ergodicity*
- **Author(s)**: Jon Harrison, Clare Pruss
- **Copyright**: Copyright © 2024 Jon Harrison, Clare Pruss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09028 (`arXiv:2411.09028v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all compiled definitions, propositions, examples, and Theorem 2 from
`LMPdraft1.tex` (before `\end{document}`), including:

- Circulant graphs `C_n(a_1, ..., a_m)` (`SimpleGraph.circulantGraph`), regularity, adjacency
  matrix, Laplacian `L = 2m I - A`, connectivity iff `gcd(n, a_1, ..., a_m) = 1`, quantum
  probability measures `quantumMeasure`, and `BasisFamilyExhibitsDQUE`.
- **Proposition 1** (plus Laplacian analogue): complex Fourier eigenbases `complexFourierBasis`
  exhibit DQUE for every circulant graph sequence (`prop_circulant_dque`,
  `prop_circulant_dque_laplacian`).
- **Section 3 spectral identities & Proposition 3**: simplicity of `λ_0 = 2m` for connected
  regular circulant graphs (`finrank_adjEuclideanEigenspace_top_eq_one_of_gcd_eq_one`,
  `finrank_adjEuclideanEigenspace_top_eq_one_of_connected`), lower bound `mult(λ_j) ≥ 2` for
  `j ≠ 0, n/2` (`two_le_finrank_adjEuclideanEigenspace_of_ne`), cyclotomic multiplicity
  classification for prime-order 4-regular circulant graphs (`fourRegEigenvalue_eq_iff_of_prime`,
  `prop_spec_multiplicity_not_dvd`, and the repaired `prop_spec_multiplicity_dvd` for `j ≠ k`),
  the explicit `13 × 13` adjacency matrix and quadruple-multiplicity witness for `C_{13}(2, 3)`
  matching Fig. 1 (`C13.pdf`), eq. (5), and Section 3 (`c13_2_3_adjMatrix_eq`,
  `c13_2_3_spectral_witness`; note Section 2 of `LMPdraft1.tex` has a minor prose slip writing
  `C_{13}(1, 3)`), and a standard-Lean-axioms disproof of the unguarded literal statement at
  `j = k = 1` (`prop_spec_multiplicity_literal_counterexample`).
- **Proposition 4**: standard real Fourier eigenbases `SimpleGraph.cycleFourierBasis` fail DQUE
  (`prop_ndque`, `prop_ndque_of_lt`, `prop_ndque_circulant`) for infinite odd-order families
  `n ≥ 3` (the standing odd-order convention implicit in Section 4, which follows automatically
  from `n.Prime` and `IsRegularCirculantGenerators` in Theorem 2).
- **Proposition 5** (basis-form proposition): sharp sector classification up to permutation and
  `±1` signs (`exists_rotatedFourierBasis_of_sector_decomposition`,
  `exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two`, `prop_basis_form_general`,
  `prop_basis_form`, `prop_basis_form_for_circulant`) and a standard-Lean-axioms literal-set
  counterexample on `C_7(1, 2)` (`prop_basis_form_literal_counterexample`).
- **Proposition 6**: rotated real Fourier eigenbases fail DQUE (`prop_no_dque_max_mult_2`,
  `prop_no_dque_max_mult_2_of_lt`, `prop_no_dque_max_mult_2_circulant`);
  `prop_no_dque_max_mult_2_of_lt` establishes the asymptotic upper bound
  `(π^2 / 6) * (p + 2/n) * (p + 4/n) * (p + 3/n) → π^2 p^3 / 6 < p` via elementary discrete
  index splitting around `⌊-n θ_{(n-1)/2} / π⌋` and exact sum-of-squares bounds rather than the
  continuous integral comparison in Section 4.
- **Theorem 2**: non-existence of real DQUE eigenbases for infinite prime-order 4-regular
  circulant graph families, for fixed generators (`thm_circulant_graph_no_real_dque`,
  `thm_circulant_graph_no_real_dque_of_generators`, Laplacian analogue
  `thm_circulant_graph_no_real_dque_laplacian`, and sequence-indexed form
  `thm_circulant_graph_no_real_dque_seq`) and for arbitrary varying regular generators
  `a₁(n), a₂(n)` (`thm_circulant_graph_no_real_dque_varying`,
  `thm_circulant_graph_no_real_dque_varying_of_generators`,
  `thm_circulant_graph_no_real_dque_varying_laplacian`), together with a joint intended-domain
  non-vacuity witness (`circulant_dque_joint_witness`).

## Formalization Notes

Two minor literal omissions in `LMPdraft1.tex` (`arXiv:2411.09028v2`)
are resolved with explicit standard-Lean-axioms counterexamples and sharp repaired statements,
preserving all downstream results:

1. **Missing distinct-index hypothesis in Proposition 3 (Section 3, `arXiv:2411.09028v2`)**:
   The literal statement reads *"If $n \mid a_1^2 + a_2^2$ then $\lambda_j = \lambda_k$ iff
   $n \mid j + k$ or $n \mid j^2 + k^2$,"* omitting the distinct-index hypothesis $j \neq k$
   assumed at the start of its proof. Without $j \neq k$, taking $j = k = 1$ on the paper's own
   example $C_{13}(2, 3)$ yields $\lambda_1 = \lambda_1$ while $13 \nmid 1 + 1$ and
   $13 \nmid 1^2 + 1^2$; this is proved in
   `Papers.arxiv_2411_09028.prop_spec_multiplicity_literal_counterexample` (`Spectra.lean`). The
   sharp repaired equivalence for distinct `j ≠ k` (`j, k : Fin n`) is proved in
   `Papers.arxiv_2411_09028.prop_spec_multiplicity_dvd`, and the full unrestricted trichotomy
   `n ∣ j - k ∨ n ∣ j + k ∨ (n ∣ a₁^2 + a₂^2 ∧ n ∣ j^2 + k^2)` over `ℕ` is proved in
   `Papers.arxiv_2411_09028.fourRegEigenvalue_eq_iff_of_prime`.
2. **Missing signs and basis ordering in Proposition 5 (Section 4, `arXiv:2411.09028v2`)**:
   The literal statement asserts that whenever $A(C_n(a_1, a_2))$ has maximum eigenvalue
   multiplicity two, every real orthonormal eigenbasis has the exact form
   $\mathcal{B}_n(\bm{\theta}_n)$ for some $\bm{\theta}_n \in [0, \pi/2]^{(n-1)/2}$. Because
   real orthonormal eigenvectors are only determined up to individual $\pm 1$ signs and basis
   ordering (and normalizing $\theta_j$ into $[0, \pi/2]$ in each 2D Fourier sector requires
   signs and possible pair swaps), negating $\mathbf{v}_0$ in `SimpleGraph.cycleFourierBasis 7`
   on $C_7(1, 2)$ produces a real orthonormal eigenbasis whose elements and range do not match
   `rotatedFourierBasis 7 θ` for any `θ`; this is proved in
   `Papers.arxiv_2411_09028.prop_basis_form_literal_counterexample`
   (`RealBasisAndBounds.lean`). The sharp classification up to a permutation `e : ι ≃ Fin n` and
   `±1` signs `σ` is proved in
   `Papers.arxiv_2411_09028.exists_rotatedFourierBasis_of_sector_decomposition`,
   `Papers.arxiv_2411_09028.exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two`,
   `Papers.arxiv_2411_09028.prop_basis_form_general`,
   `Papers.arxiv_2411_09028.prop_basis_form`, and
   `Papers.arxiv_2411_09028.prop_basis_form_for_circulant`. Since quantum probability measures
   are invariant under $\pm 1$ signs and basis reordering
   (`Papers.arxiv_2411_09028.basisFamilyExhibitsDQUE_congr_unit_equiv`), all downstream non-DQUE
   results hold unchanged.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2411_09028.lean`](Papers/arxiv_2411_09028/) | Umbrella re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2411_09028/Defs.lean) | Circulant graph generators, `circulantGraphFin`, Laplacian, connectivity, `quantumMeasure`, `IsAdjEigenbasis`, `IsLapEigenbasis`, `BasisFamilyExhibitsDQUE`, `rotatedFourierBasis` |
| [`ComplexDQUE.lean`](Papers/arxiv_2411_09028/ComplexDQUE.lean) | Normalized complex Fourier basis, eigenvalues, Proposition 1 (`prop_circulant_dque`, `prop_circulant_dque_laplacian`), `C_{13}(2, 3)` complex DQUE witness |
| [`Spectra.lean`](Papers/arxiv_2411_09028/Spectra.lean) | Real/rotated Fourier eigenspaces, multiplicity bounds (`finrank_adjEuclideanEigenspace_top_eq_one_of_connected`, `two_le_finrank_adjEuclideanEigenspace_of_ne`), Proposition 3 (`prop_spec_multiplicity_not_dvd`, `prop_spec_multiplicity_dvd`), `C_{13}(2, 3)` adjacency matrix & spectral witness (`c13_2_3_adjMatrix_eq`, `c13_2_3_spectral_witness`), `prop_spec_multiplicity_literal_counterexample` |
| [`RealBasisAndBounds.lean`](Papers/arxiv_2411_09028/RealBasisAndBounds.lean) | Proposition 4 (`prop_ndque`, `prop_ndque_of_lt`), Proposition 5 sector classification, `C_7(1, 2)` counterexample (`prop_basis_form_literal_counterexample`), Proposition 6 (`prop_no_dque_max_mult_2`, `prop_no_dque_max_mult_2_of_lt`) |
| [`FourthMoment.lean`](Papers/arxiv_2411_09028/FourthMoment.lean) | Discrete fourth-moment Parseval bound and uniform prime witness `exists_non_dque_witness_at_prime` |
| [`MainTheorem.lean`](Papers/arxiv_2411_09028/MainTheorem.lean) | `prop_basis_form_general`, `prop_basis_form`, `prop_basis_form_for_circulant`, `prop_ndque_circulant`, `prop_no_dque_max_mult_2_circulant`, Theorem 2 (`thm_circulant_graph_no_real_dque`, `_of_generators`, `_laplacian`, `_varying`, `_varying_of_generators`, `_varying_laplacian`, `_seq`), `circulant_dque_joint_witness` |
