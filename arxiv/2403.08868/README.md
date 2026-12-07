# Partitioned Quantum Subspace Expansion (`arXiv:2403.08868v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, iterative algorithm invariants,
classical post-processing reconstructions, resource cost bounds, and benchmark quantum models of
Tom O'Leary, Lewis W. Anderson, Dieter Jaksch, and Martin Kiffner, *Partitioned Quantum Subspace
Expansion* (`arXiv:2403.08868v3`, *Quantum* 9, 1726 (2025), DOI `10.22331/q-2025-05-05-1726`).

All definitions, theorems, witnesses, and formalization-note counterexamples live inside
`namespace Papers.arxiv_2403_08868` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Partitioned Quantum Subspace Expansion*
- **Author(s)**: Tom O'Leary, Lewis W. Anderson, Dieter Jaksch, Martin Kiffner
- **Copyright**: Copyright © 2025 Tom O'Leary, Lewis W. Anderson, Dieter Jaksch, Martin Kiffner (initial arXiv preprint 2024; published in *Quantum* 9, 1726, 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08868v3 (`arXiv:2403.08868v3`); DOI: https://doi.org/10.22331/q-2025-05-05-1726
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`main.tex` of `arXiv:2403.08868v3`) is a quantum-algorithms paper
combining exact mathematical derivations (Sections 2.1–2.3, Section 3 model definitions and error
metrics, Section 4 IQAE comparison and symmetry analysis, Appendix B Real-Time Evolution basis,
and Appendix C classical post-processing and complexity analysis) with empirical numerical
simulations of noisy 10-qubit spin-ring and H$_6$ instances (Section 3 plots, Appendix A,
Appendix B plots, and Appendix D histograms). This formalization proves all mathematical
definitions, algebraic identities, variational bounds, algorithm termination/correctness
invariants, classical cost bounds, and benchmark Hamiltonian constructions under standard Lean
axioms; empirical floating-point and Monte-Carlo simulation plots are outside the scope of
formal proof.

## Upstream Libraries Reused

- **`Mathlib`**: `Matrix.gram` / `posSemidef_gram` / `posDef_gram_iff_linearIndependent`
  (`Mathlib.Analysis.InnerProductSpace.GramMatrix`), `Matrix.IsHermitian.eigenvectorUnitary` /
  `spectral_theorem` (`Mathlib.Analysis.Matrix.Spectrum`), `Matrix.PosDef`
  (`Mathlib.Analysis.Matrix.PosDef`), `NormedSpace.exp` / `Matrix.exp_add_of_commute` /
  `Matrix.exp_conjTranspose` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`),
  `Polynomial.aeval` (`Mathlib.Algebra.Polynomial.AlgebraMap`), `Module.End.eigenspace`
  (`Mathlib.LinearAlgebra.Eigenspace.Basic`), and `Asymptotics.IsBigO`
  (`Mathlib.Analysis.Asymptotics.Defs`).
- **`PaperLib`**: `PaperLib.Matrix.IsHermitian.rayleighQuot`, `minEigenval`,
  `minEigenval_le_rayleighQuot`, and `exists_unit_eigenvector_minEigenval`
  (`PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh`).
- **`CslibFrontier`**: `Matrix.toeplitz` and `Matrix.exists_toeplitz_eq_iff`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz`),
  `Cslib.Quantum.pauliXPow`, `pauliZPow`, and `pauliString`
  (`CslibFrontier.Foundations.Quantum.PauliTwirl`), and `Cslib.BitString.signVal`
  (`CslibFrontier.Foundations.Data.BitString.Sign`).

## Module Layout & Source Correspondence

| Module | Source section (`main.tex`) | Key formalized declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2403_08868/QSE.lean` | Sec. 2.1, Sec. 2.3 | `trialState`, `qseHamMatrix`, `qseOverlapMatrix`, `ritzQuotient`, `IsGenEigpair`, `isGenEigpair_of_isMin_ritzQuotient`, `exists_min_ritzQuotient_on_submodule`, `exists_optimal_qse_solution`, `energyVariance`, `energyVariance_eq_zero_iff`, `literalEnergyVariance_counterexample_eigenvector`, `literalEnergyVariance_counterexample_non_eigenvector`, `krylovBasis`, `krylovSubspace`, `mem_krylovSubspace_iff_exists_poly`, `krylovQSEHamMatrix_self_isHankel`, `krylovQSEOverlapMatrix_self_isHankel`, `krylovQSEOverlapMatrix_self_determined_by_ham`, `hamPowerMoment_variance_nonneg`, `tqseProjector`, `tqseOverlapMatrix_posDef`, `tqse_isGenEigpair_iff_reduced_eigenvector`, `tqseThreshold_nonneg` |
| `Papers/arxiv_2403_08868/PQSE.lean` | Sec. 2.2, Sec. 2.2.1, Sec. 4 | `partitionOrder`, `partitionOrder_eq_int_formula`, `IsPQSEChain`, `krylovSubspace_le_of_mem_krylovSubspace`, `pqse_krylovSubspace_le_partitionOrder`, `pqse_krylovSubspace_le_of_order_le`, `pqse_energy_ge_full_qse`, `pqse_chain_energy_le_init`, `krylovSubspace_le_eigenspace_of_commute`, `pqseChain_orthogonal_of_distinct_symmetry_sector`, `literalPQSEStep_never_breaks_of_one_preserves`, `literalPQSEStep_stalls_when_one_optimal`, `literalPQSE_nontermination_witness`, `pqseRun`, `pqseRun_energy_eq`, `pqseRun_score_le`, `pqseRun_partitionOrder_le`, `pqseRun_partitions_length_le`, `pqseRun_state_mem_krylovSubspace` |
| `Papers/arxiv_2403_08868/Reconstruction.lean` | App. C.1, App. C.2, App. C.3 | `PQSEStep`, `pqseState`, `pqseState_take_isPQSEChain`, `cauchyConv`, `accumulatedCoeffs`, `accumulatedCoeffs_concat`, `pqse_observable_reconstruction`, `pqse_general_qseHamMatrix_eq_sum`, `pqse_general_qseOverlapMatrix_eq_sum`, `literal_eq49_counterexample`, `stepInnerCoeffs`, `innerCoeffCount`, `innerCoeffCount_eq_int_formula`, `innerCoeffCount_exceeds_two_mul_sub_two_at_budget`, `accumulatedInnerCoeffs`, `accumulatedInnerCoeffs_eq_autocorrelation`, `pqse_hamPower_expectation_eq_sum`, `pqse_ham_overlap_matrix_eq_sum`, `pqse_ham_matrix_eq_sum`, `pqse_moment_exponent_bounds`, `pqse_variance_max_moment_index`, `literal_eq22_unshifted_counterexample`, `pqseIterationCost`, `pqseIterationCost_le`, `pqseIterationCost_isBigO`, `pqseTotalCost_le` |
| `Papers/arxiv_2403_08868/ModelsAndRTE.lean` | App. B, Sec. 3, Sec. 4 | `rteOperator`, `rteOperator_pow`, `rteOperator_mem_unitaryGroup`, `rteQSEOverlapMatrix_isToeplitz`, `rteQSEHamMatrix_isToeplitz`, `rteOptimalTimestep_spectral_bound`, `rte_pqse_observable_reconstruction`, `sitePauliX`/`Y`/`Z`, `heisenbergRingHam`, `heisenbergRingHam_isHermitian`, `heisenbergRingHam_zero_ground_state`, `IsFermionicCAR`, `electronicStructureHam`, `electronicStructureHam_isSymmetric`, `jwAnnihilate`, `jwCreate`, `jw_isFermionicCAR`, `relEnergyError`, `avgRelEnergyError`, `minAvgRelEnergyError`, `iqaePow_eq_sum`, `krylovSubspace_le_iqaeSpan` |
| `Papers/arxiv_2403_08868/Witnesses.lean` | Joint non-vacuity | `heisenberg_two_qubit_pqse_nonvacuity`, `pqseRun_early_termination_nonvacuity`, `fermionic_two_orbital_car_nonvacuity`, `rte_two_qubit_toeplitz_nonvacuity` |
| `Papers/arxiv_2403_08868.lean` | Root umbrella | Re-exports all five modules above. |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2403.08868v3`), four statement-level discrepancies in
compiled equations and pseudocode required clarification or repair. Equation numbers below follow
the compiled numbering of `main.tex` (where every line of an unlabeled `align` environment is
numbered). Each note is accompanied by a compiling counterexample theorem proved under standard
Lean axioms together with the sharpened theorem used downstream:

1. **Normalization factor in the variance formula (Sec. 2.1, Eq. (6))**:
   The source writes
   $\mathrm{var}(H, |\psi\rangle) = \frac{1}{\langle\psi|\psi\rangle}(\langle\psi|H^2|\psi\rangle - \langle\psi|H|\psi\rangle^2)$
   and asserts that it vanishes if and only if $|\psi\rangle$ solves the full eigenvalue problem.
   When $|\psi\rangle$ is not unit-normalized, the second term lacks a second factor of
   $\langle\psi|\psi\rangle^{-1}$:
   - `Papers.arxiv_2403_08868.literalEnergyVariance_counterexample_eigenvector` exhibits the
     Hermitian operator $H = \mathrm{diag}(1, -1)$ and eigenvector $|\psi\rangle = 2|0\rangle$
     where the literal expression evaluates to $-3 \neq 0$.
   - `Papers.arxiv_2403_08868.literalEnergyVariance_counterexample_non_eigenvector` exhibits
     $H = \mathrm{diag}(1, 2)$ and non-eigenvector $|\psi\rangle = (\sqrt{5}/3, \sqrt{5}/3)$
     where the literal expression vanishes even though $|\psi\rangle$ is not an eigenvector.
   - **Clarification / repair**: On unit states ($\|\psi\| = 1$), literal Eq. (6) holds verbatim
     (`literalEnergyVariance_eq_zero_iff_of_norm_eq_one`). On arbitrary nonzero states, the
     scale-invariant variance
     `energyVariance H ψ = (⟪ψ, H² ψ⟫).re / ‖ψ‖² - (ritzQuotient H ψ)²` vanishes iff $|\psi\rangle$
     is an eigenvector of $H$ (`energyVariance_eq_zero_iff`).

2. **Lower range bound `q = 1` and termination in the PQSE loop (Sec. 2.2.1)**:
   Step 3(b)–(c) minimizes variance over $1 \le q \le r_{\max}$, while Step 3(e) breaks strictly
   when $\mathrm{var}(H, |\psi_{P-1}\rangle) < \mathrm{var}(H, |\psi_P\rangle)$ and otherwise
   updates $r_{\max} \leftarrow r_{\max} - (r_P - 1)$. Because $\mathcal{K}_1(H, |\psi_{P-1}\rangle)$
   is spanned by $|\psi_{P-1}\rangle$, including $q = 1$ forces
   $\min_{1 \le q \le r_{\max}} \mathrm{var}(H, |q\rangle) \le \mathrm{var}(H, |\psi_{P-1}\rangle)$,
   making the strict `<` break condition unreachable (`literalPQSEStep_never_breaks_of_one_preserves`),
   and whenever $r_P = 1$ is chosen (for instance when $|\psi_0\rangle$ is already an eigenstate),
   both $r_{\max}$ and $O(\mathcal{R})$ remain unchanged so the `while` loop never terminates
   (`literalPQSEStep_stalls_when_one_optimal`, `literalPQSE_nontermination_witness`). In addition,
   Step 3(d) overwrites $|\psi_P\rangle$ before the Step 3(e) `break` check while Step 4 returns
   `E_g, |\psi_P⟩`.
   - **Clarification / repair**: Restricting the candidate range to $2 \le q \le r_{\max}$
     (matching Appendix C.2, Eq. (46)) and returning the last accepted state on
     `break` yields `pqseRun`, which is proved to terminate in at most $R - 1$ iterations, satisfy
     $O(\mathcal{R}) \le R$, preserve variance monotonicity, keep `energy = ritzQuotient H state`,
     and admit early termination (`pqseRun_early_termination_nonvacuity`).

3. **Coefficient index shift in $H^{\{P\}}_{ij}$ and count/index off-by-one for $N_P$ (Appendix C.1, Eq. (26) & Eq. (40); Appendix C.2, after Eq. (45))**:
   Equation (26) writes $H^{\{P\}}_{ij} = \sum_{m=1}^{N_H} o_m \langle\phi_0|H^{i+j+m}|\phi_0\rangle$
   using the unshifted coefficients $o_m$ from $S^{\{P\}}_{ij}$ (Eq. (27)), whereas shifting the
   summation index from $m = 0$ to $m' = m + 1$ requires $o_{m'-1}$
   (`literal_eq22_unshifted_counterexample` shows the unshifted sum evaluates to $0$ instead of $1$
   for $H = \mathrm{diag}(1, -1)$ and $|\phi_0\rangle = |0\rangle$). Similarly,
   $N_P = 2 \sum_{i=1}^P r_i - 2P + 1 = 2 O(\mathcal{R}) - 1$ (Eq. (40)) is the *count* of
   coefficients (bounded by $2R - 1$, as noted in Appendix C.1 after Eq. (43)), while the
   maximum summation index is $N_P - 1 = 2 O(\mathcal{R}) - 2 \le 2R - 2$; at $O(\mathcal{R}) = R$,
   $N_P = 2R - 1 > 2R - 2$ (`innerCoeffCount_exceeds_two_mul_sub_two_at_budget`), clarifying the
   bound $0 \le N_P \le 2R - 2$ stated in Appendix C.2 after Eq. (45).
   - **Clarification / repair**: `pqse_ham_matrix_eq_sum` proves both the unshifted-exponent form
     $\sum_{m=0}^{N_P - 1} o_m \langle\phi_0|H^{i+j+1+m}|\phi_0\rangle$ and the shifted form
     $\sum_{m'=1}^{N_P} o_{m'-1} \langle\phi_0|H^{i+j+m'}|\phi_0\rangle$, together with the exact
     bounds $N_P \le 2R - 1$ and $N_P - 1 \le 2R - 2$ (`innerCoeffCount_le_two_mul_sub_one`).

4. **Omitted convolution constraint $k + m = m''$ in the general-basis coefficient update (Appendix C.3, Eqs. (58)–(59))**:
   Equations (58) and (59) omit the constraint $k + m = m''$ beneath the double sum (unlike
   Eq. (52) for the two-step update), making the literal RHS independent of $m''$.
   `literal_eq49_counterexample` exhibits a concrete 2-step example on $A = \mathrm{diag}(1, -1)$
   where substituting the unconstrained literal Eq. (59) coefficients into Eq. (60) produces $5$
   instead of $\langle\psi_2|\psi_2\rangle = 1$.
   - **Clarification / repair**: Restoring the Cauchy convolution constraint $k + m = m''$
     (`accumulatedCoeffs_concat`) yields the exact general-basis observable reconstruction theorem
     (`pqse_observable_reconstruction`, Eq. (60)) and exact `(P+1)`-th QSE matrix reconstructions
     (`pqse_general_qseHamMatrix_eq_sum`, `pqse_general_qseOverlapMatrix_eq_sum`).

*Minor editorial notes*: In Section 4, prose refers to the variational principle as constraining
the trial energy to be "less than" (rather than greater than or equal to) the true ground-state
energy; `minEigenval_le_ritzQuotient` formalizes the true lower bound
$E_{\mathrm{GS}} \le E(|\psi\rangle)$. In Appendix C.2 (Eq. (46)), the maximum candidate order
allowed by Eq. (43) ($A + r_{P+1} - 1 \le R$) is $R - A + 1$ rather than $R - A$;
`pqseIterationCost_le` and `literalPQSEIterationCost_le` prove the $\mathcal{O}(R^4)$ bound for
both ranges.
