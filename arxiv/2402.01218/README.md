# Lean 4 Formalization of `arXiv:2402.01218v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper:

> **Double or nothing: a Kolmogorov extension theorem for multitime (bi)probabilities in quantum mechanics**
> Davide Lonigro, Fattah Sakuldee, Łukasz Cywiński, Dariusz Chruściński, and Piotr Szańkowski
> `arXiv:2402.01218v3` · *Quantum* 8, 1447 (2024)

## Formalization Notes

Source: Davide Lonigro, Fattah Sakuldee, Łukasz Cywiński, Dariusz Chruściński, and Piotr
Szańkowski, *"Double or nothing: a Kolmogorov extension theorem for multitime (bi)probabilities in
quantum mechanics"*, `arXiv:2402.01218v3` (*Quantum* 8, 1447 (2024)), compiled file
`manuscript.tex`.

All numbered assumptions, definitions, lemmas, propositions, and theorems in Sections 2, 3, and
Appendix A hold as stated in `arXiv:2402.01218v3` and are formalized faithfully without
modification. In the Section 4 discussion subsections, two minor normalization and matrix-indexing
discrepancies appear in auxiliary formulas; both are recorded below together with two-dimensional
Hilbert-space counterexamples and repairs.

---

### 1. Normalization of Generic Bi-Probabilities (`manuscript.tex:723–728`, Section 4.2)

- **Compiled location**: Section 4.2, display equation at `manuscript.tex:723–726` and prose claim at
  `manuscript.tex:728`.
- **Source statement**: For a $d$-dimensional Hilbert space $\mathcal{H}$ with reference
  orthonormal basis $\{|k\rangle\}_{k=1}^d$ and unitary operators $\hat U_1, \dots, \hat U_n$,
  the generic bi-probabilities are defined by
  $$Q_{\bm{\hat{U}}_n}(\bm{k}_n^+, \bm{k}_n^-) := \delta_{k_n^+, k_n^-}\,\delta_{k_1^+, k_1^-}
    \operatorname{tr}\!\left[
      \left(\prod_{j=n}^1 \hat U_j |k_j^+\rangle\langle k_j^+| \hat U_j^\dagger\right)
      \left(\prod_{j=1}^n \hat U_j |k_j^-\rangle\langle k_j^-| \hat U_j^\dagger\right)
    \right],$$
  followed by the statement that the family of such functions, together with the family of their
  diagonal parts, fulfills all properties of Proposition 3.2 (`(Q1)`–`(Q4)`) and Proposition 3.3
  (`(P1)`–`(P4)`).
- **Note**: Properties `(Q2)`–`(Q4)` (causality, positive semidefiniteness, and
  bi-consistency) and `(P2)`–`(P4)` (nonnegativity, Cauchy–Schwarz bound, causality of
  measurements, and measurement inconsistency) hold verbatim, as proved in
  `genericBiProb_causality`, `genericBiProb_posSemidef`, `genericBiProb_biConsistent`,
  `genericProb_nonneg`, `norm_genericBiProb_le_sqrt_mul_sqrt`, `genericProb_sum_last`, and
  `genericProb_inconsistency` (`Papers/arxiv_2402_01218/MultiObservableBiProb.lean`). However,
  because the definition omits a trace-$1$ density operator inside the trace, summing over all
  index tuples yields $\operatorname{tr}(\hat 1_{\mathcal{H}}) = d$ rather than $1$ in `(Q1)` and
  `(P1)`:
  $$\sum_{\bm{k}_n^+, \bm{k}_n^-} Q_{\bm{\hat{U}}_n}(\bm{k}_n^+, \bm{k}_n^-)
    = \sum_{\bm{k}_n} Q_{\bm{\hat{U}}_n}(\bm{k}_n, \bm{k}_n) = d.$$
  Whenever $d = \dim \mathcal{H} \ge 2$, this total sum is strictly greater than $1$. Note that
  keeping $Q_{\bm{\hat{U}}_n}$ unrescaled (with total sum $d$) is the convention required by the
  subsequent linear decomposition (Eq. (4.12), `manuscript.tex:731–737`,
  where the state eigenvalues $\sqrt{\rho(k_1^+)\rho(k_1^-)}$ supply the trace-$1$ normalization)
  and is consistent with the upper bound $d^2 \exp(2(d-1)\operatorname{Length}(\gamma))$ at
  `manuscript.tex:753–755`.
- **Counterexample on genuine carriers**: `Papers.arxiv_2402_01218.genericBiProb_sum_ne_one_fin_two`
  (`Papers/arxiv_2402_01218/MultiObservableBiProb.lean`) instantiates $\mathcal{H} = \mathbb{C}^2$
  (`EuclideanSpace ℂ (Fin 2)`) with its standard orthonormal basis and identity unitary $\hat U_1 = \hat 1$,
  proving that the total sum equals $2 \neq 1$.
- **Formalized resolution**: `genericBiProb_sum_eq_card` and `genericProb_sum_eq_card` establish
  the exact total sum $\dim \mathcal{H} = \text{card}(\iota)$, while
  `normalizedGenericBiProb_sum_eq_one` proves that rescaling by $(\dim \mathcal{H})^{-1}$ on any
  nonempty basis restores unit normalization.

---

### 2. Transposed Matrix Indexing in Quantum-Comb Inner Product (`manuscript.tex:805`, Section 4.3)

- **Compiled location**: Section 4.3, prose equation at `manuscript.tex:805`.
- **Source statement**: To express the finite-tuple expectation
  $\operatorname{E}_{\bm{t}_n}[X_{\bm{t}_n}] = \sum_{\bm{f}_n^+, \bm{f}_n^-} Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-) X_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)$
  (Eq. (2.8)) as a Hilbert–Schmidt matrix inner product analogous to the quantum-comb expectation
  formula in Section 4.3, `manuscript.tex:805` defines
  $$[\mathbf{Q}]_{\bm{f}_n^-, \bm{f}_n^+} := Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)^*, \qquad
    [\mathbf{X}]_{\bm{f}_n^+, \bm{f}_n^-} := X_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-),$$
  and writes $\operatorname{E}_{\bm{t}_n}[X_{\bm{t}_n}] = \operatorname{tr}(\mathbf{Q}^\dagger \cdot \mathbf{X})$.
- **Note**: Because the conjugate transpose $\mathbf{Q}^\dagger$ transposes indices in
  addition to complex conjugation, the literal entry assignment
  $[\mathbf{Q}]_{\bm{f}_n^-, \bm{f}_n^+} = Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)^*$ gives
  $[\mathbf{Q}^\dagger]_{\bm{f}_n^+, \bm{f}_n^-} = ([\mathbf{Q}]_{\bm{f}_n^-, \bm{f}_n^+})^* = Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)$,
  so matrix multiplication evaluates the transposed-observable pairing
  $$\operatorname{tr}(\mathbf{Q}^\dagger \cdot \mathbf{X})
    = \sum_{\bm{f}_n^+, \bm{f}_n^-} [\mathbf{Q}^\dagger]_{\bm{f}_n^+, \bm{f}_n^-} [\mathbf{X}]_{\bm{f}_n^-, \bm{f}_n^+}
    = \sum_{\bm{f}_n^+, \bm{f}_n^-} Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-) X_{\bm{t}_n}(\bm{f}_n^-, \bm{f}_n^+)$$
  (`trace_conjTranspose_biProbMatrixPaper_mul` in `Papers/arxiv_2402_01218/QubitAndCombs.lean`)
  rather than $\sum_{\bm{f}_n^+, \bm{f}_n^-} Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-) X_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)$.
  Whenever $Q_{\bm{t}_n}$ has non-real off-diagonal entries, these two sums need not coincide even
  when $\mathbf{X}$ is Hermitian.
- **Counterexample on genuine carriers**: `Papers.arxiv_2402_01218.qubit_trace_biProbMatrixPaper_ne_sum`
  (`Papers/arxiv_2402_01218/QubitAndCombs.lean`) exhibits a Hermitian trajectory-indexed matrix
  $\mathbf{X}$ on the two-dimensional qubit system ($\mathcal{H} = \mathbb{C}^2$,
  $\hat H = \frac{1}{2}\hat\sigma_x$, $\hat\rho = |{+_x}\rangle\langle{+_x}|$, Pauli-$z$ PVM at
  times $(0, \pi/2)$, where $Q((0,0),(1,0)) = i/4$) for which
  $\operatorname{tr}(\mathbf{Q}^\dagger \cdot \mathbf{X}) \neq \sum_{\bm{f}^+, \bm{f}^-} Q(\bm{f}^+, \bm{f}^-) X(\bm{f}^+, \bm{f}^-)$.
- **Formalized resolution**: Both natural repairs are formalized in
  `Papers/arxiv_2402_01218/QubitAndCombs.lean`:
  1. Setting $[\mathbf{Q}]_{\bm{f}_n^+, \bm{f}_n^-} := Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)^*$
     (`biProbMatrix`, which remains Hermitian positive semidefinite of trace $1$ by
     `posSemidef_biProbMatrix_quantumBiProb` and `trace_biProbMatrix_quantumBiProb`) gives
     $\operatorname{tr}(\mathbf{Q}^\dagger \cdot \mathbf{X}) = \langle \mathbf{Q}, \mathbf{X} \rangle_{\mathrm{F}} = \sum_{\bm{f}_n^+, \bm{f}_n^-} Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-) X_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)$
     (`trace_conjTranspose_biProbMatrix_mul`, `frobenius_inner_biProbMatrix_eq_sum`).
  2. Equivalently, keeping $[\mathbf{Q}]_{\bm{f}_n^-, \bm{f}_n^+} := Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)^*$
     (`biProbMatrixPaper`) and replacing $\mathbf{Q}^\dagger$ by $\mathbf{Q}^\mathsf{T}$ whenever
     $Q_{\bm{t}_n}(\bm{f}_n^+, \bm{f}_n^-)^* = Q_{\bm{t}_n}(\bm{f}_n^-, \bm{f}_n^+)$ also
     recovers the exact expectation (`trace_transpose_biProbMatrixPaper_mul`).

## Source & Attribution

- **Title**: *Double or nothing: a Kolmogorov extension theorem for multitime (bi)probabilities in quantum mechanics*
- **Author(s)**: Davide Lonigro, Fattah Sakuldee, Łukasz Cywiński, Dariusz Chruściński, Piotr Szańkowski
- **Copyright**: Copyright © 2024 Davide Lonigro, Fattah Sakuldee, Łukasz Cywiński, Dariusz Chruściński, Piotr Szańkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01218 (`arXiv:2402.01218v3`); DOI: https://doi.org/10.22331/q-2024-08-27-1447; Quantum 8, 1447 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, proposition, lemma, definition, assumption, and mathematical remark across
Sections 2, 3, 4, and Appendix A of `arXiv:2402.01218v3` is formalized inside
`namespace Papers.arxiv_2402_01218` and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external
megatheorem axioms, and zero unproved conjecture hypotheses.

- **Canonical carriers**: Complex measures, variations, product $\sigma$-algebras, Borel spaces,
  and bounded/compact continuous function algebras are represented directly via Mathlib's
  `MeasureTheory.ComplexMeasure`, `MeasureTheory.VectorMeasure.variation`, `MeasurableSpace.pi`,
  and `ContinuousMap` together with TauCeti's compact Riesz–Markov–Kakutani representation and
  vector-measure Radon–Nikodym theory. Quantum states, projective measurements, finite-dimensional
  Hilbert spaces, and time-dependent unitary propagators are represented on canonical inner-product
  spaces `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]` via
  `QuantumInformation.IsDensityOperator`, `QuantumInformation.IsProjectiveMeasurement`, and
  `TauCeti.linearPropagator`.
- **Non-theorem prose boundaries**: Purely motivational remarks outside the mathematical results of
  the paper—namely the illustrative open-system environment-coupling formula in Section 1.1 and
  the open questions posed for future work at the end of Section 4.2 (existence/uniqueness of a
  single infinite-length "grandmaster" path across all multi-observable tuples) and Section 5
  (infinite-dimensional unbounded/continuous-spectrum extensions)—are narrative discussion rather
  than proved claims in `arXiv:2402.01218v3`.
- **Statement discrepancies**: All numbered claims in Sections 2, 3, and Appendix A hold verbatim.
  Two minor normalization and matrix-index conventions in the Section 4 discussion (`manuscript.tex:728`
  and `manuscript.tex:805`) are documented with two-dimensional qubit counterexamples and repaired
  identities in `## Formalization Notes`.

## Module Map

All modules are exported through [`Papers/arxiv_2402_01218.lean`](Papers/arxiv_2402_01218/):

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`ComplexMeasureFoundations.lean`](Papers/arxiv_2402_01218/ComplexMeasureFoundations.lean) | Appendices A.1, A.3 | Complex-measure variation bounds (`norm_complexMeasure_apply_le_variation`), polar decomposition (`complexMeasure_polar_decomposition`), integral triangle inequality (`norm_complexMeasure_integral_le`), dominated convergence theorem for complex measures (`complexMeasure_dominated_convergence`), complex Riesz–Markov theorem on compact Hausdorff spaces (`riesz_markov_complex`, `riesz_markov_norm_eq`, `riesz_markov_positive_iff`), metric-space measure-determining lemma (`eq_of_integral_continuous_real_eq`), and `trimComplexMeasure`. |
| [`ComplexKolmogorov.lean`](Papers/arxiv_2402_01218/ComplexKolmogorov.lean) | Appendices A.2, A.3 | Coordinate projections (`coordProj`), consistent families of complex Borel measures (`IsConsistentComplexFamily`) and embedding invariance of integrals (`IsConsistentComplexFamily.integral_comp_embedding`), Stone–Weierstrass density of finite-coordinate continuous functions (`dense_finCoordSubalgebra`), Dynkin $\pi$-$\lambda$ cylinder uniqueness (`complexMeasure_pi_eq_of_cylinder_eq`), and the Kolmogorov extension theorem for complex measures on arbitrary products of compact metric spaces (`kolmogorov_extension_complex_borel`, `kolmogorov_extension_complex`, `kolmogorov_extension_complex_positive`, `kolmogorov_extension_complex_variation_le`). |
| [`BiProbabilityExtension.lean`](Papers/arxiv_2402_01218/BiProbabilityExtension.lean) | Section 2, Remark A.9 | Bi-consistency (`IsBiConsistentFamily`) and uniform $\ell^1$ boundedness (`IsUniformlyBoundedBiProbFamily`, Assumption 2.1), finite-tuple expectations (`biProbAverage`) and Cauchy/uniform-limit master averages (`biProbability_extension_tendsto_average`), discrete complex bi-measures (`discreteBiMeasure`), decoherence positive semidefiniteness (`posSemidef_discreteBiMeasure_matrix`), grade-2 quantum measures (`diagQuantumMeasure_union_three`, `exists_diagQuantumMeasure_not_additive`), and Theorem 2.2 (`biProbability_extension_theorem`, `biProbability_extension_theorem_integral`, `biProbability_extension_map_restrictTrajPair`). |
| [`QuantumBiProbabilities.lean`](Papers/arxiv_2402_01218/QuantumBiProbabilities.lean) | Section 3, Prop. 3.2, Prop. 3.3, Def. 3.4, Lemma 3.5 | Time-ordered operator products (`leftOrderedFinProd`, `rightOrderedFinProd`), Dyson unitary propagator (`unitaryPropagator`), Heisenberg-evolved PVM (`evolvedProj`), `quantumBiProb` and `quantumProb`, Proposition 3.2 (`quantumBiProb_sum_eq_one`, `quantumBiProb_causality`, `quantumBiProb_posSemidef`, `quantumBiProb_biConsistent`), Proposition 3.3 (`quantumProb_nonneg`, `quantumProb_sum_eq_one`, `norm_quantumBiProb_le_sqrt_mul_sqrt`, `quantumProb_sum_last`, `quantumProb_inconsistency`), non-uniform $|\Omega|^n$ bound (`biProbL1Norm_quantumBiProb_le_card_pow`), and time-mesh refinement monotonicity (`IsTimeMeshRefinement`, `biProbL1Norm_le_of_isTimeMeshRefinement`). |
| [`QuantumUniformBound.lean`](Papers/arxiv_2402_01218/QuantumUniformBound.lean) | Section 3.2, Prop. 3.6 | Rank-1 PVM coarse-graining reduction (`rankOnePVM`, `exists_rankOne_refinement`, `biProbL1Norm_mapDomain_le`), rank-1 amplitude product expansion (`quantumBiProb_rankOnePVM_eq`), off-diagonal transition-amplitude integral estimates (`norm_inner_unitaryPropagator_le_integral_of_orthogonal`, `sum_norm_inner_unitaryPropagator_le_exp`), and Proposition 3.6 (`biProbL1Norm_quantumBiProb_le_Icc`, `biProbL1Norm_quantumBiProb_le_Icc_zero`, `sSup_biProbL1Norm_quantumBiProb_le`, `biProbL1Norm_quantumBiProb_extendIcc_le`). |
| [`QuantumExtension.lean`](Papers/arxiv_2402_01218/QuantumExtension.lean) | Section 1.2, Theorem 3.1, Section 4.1 | Theorem 3.1 (`quantum_biProbability_extension_Icc`, `quantum_biProbability_extension_Icc_integral`, `quantum_biProbability_extension_continuousOn_Icc`, `quantum_biProbability_extension_zero_T`), canonical master complex bi-measure (`quantumMasterMeasureIcc`) reproducing both bi-probabilities (`quantumMasterMeasureIcc_integral_biProb`) and sequential probabilities (`quantumMasterMeasureIcc_integral_prob`), nested-interval restriction compatibility (`quantumMasterMeasureIcc_map_restrictTrajPair`, `quantumMasterMeasureIcc_tower_map`), classical single-trajectory diagonal reduction (`classical_diagonal_biIntegral_eq_singleIntegral`), and joint two-dimensional qubit instantiation (`qubit_quantumMasterMeasure_nonclassical_and_no_infinite_horizon`). |
| [`QubitAndCombs.lean`](Papers/arxiv_2402_01218/QubitAndCombs.lean) | Sections 4.1, 4.3 | Canonical two-dimensional qubit dynamics (`QubitHilbert`, `unitaryPropagator_qubitHamiltonian`), single-time precession formulas and $T \to \infty$ non-convergence (`qubit_singleTime_biProb_plus`, `qubit_singleTime_biProb_minus`, `qubit_singleTime_biProb_not_tendsto_atTop`), two-time Kolmogorov inconsistency (`qubit_twoTime_kolmogorov_inconsistent`), quantum-comb matrix inner-product representation (`biProbMatrixPaper`, `biProbMatrix`, `qubit_trace_biProbMatrixPaper_ne_sum`, `trace_conjTranspose_biProbMatrix_mul`, `frobenius_inner_biProbMatrix_eq_sum`), Schatten–Hölder inequality (`posSemidef_comb_holder_inequality`), and non-CP bi-instruments (`biInstrument`, `sum_biInstrument_eq_id`, `biInstrument_not_isPositive_densityOperator_of_ne`, `trace_leftOrderedFinProd_biInstrument_eq_quantumBiProb`). |
| [`MultiObservableBiProb.lean`](Papers/arxiv_2402_01218/MultiObservableBiProb.lean) | Section 4.2 | Multi-observable quantum bi-probabilities (`multiObsQuantumBiProb`, `multiObsQuantumProb`) and their `(Q1)`–`(Q4)` and `(P1)`–`(P4)` properties, generic unitary-tuple bi-probabilities (`genericBiProb`, `genericBiProb_eq_prod`, `genericBiProb_sum_eq_card`, `genericBiProb_sum_ne_one_fin_two`, `normalizedGenericBiProb_sum_eq_one`), linear decomposition (`multiObsQuantumBiProb_eq_sum_genericBiProb`), and basis-overlap $\ell^1$ bound (`biProbL1Norm_multiObsQuantumBiProb_le_sq`). |
| [`UnitaryPathExtension.lean`](Papers/arxiv_2402_01218/UnitaryPathExtension.lean) | Section 4.2 | Zero-Hamiltonian overlap bound (`biProbL1Norm_multiObs_zero_ham_le_sq`) and $2^m$ $\ell^1$ growth for alternating Pauli-$z$/Pauli-$x$ qubit measurements (`biProbL1Norm_multiObs_qubitAlternatingPVM`, `biProbL1Norm_multiObs_qubit_mub_unbounded`), smooth unitary paths and path length (`unitaryPath`, `unitaryPathLength`, `integral_norm_deriv_unitaryPath_eq_length`), path uniform $\ell^1$ bound (`sSup_biProbL1Norm_genericBiProb_unitaryPath_le`) and master bi-measure extension (`unitaryPath_genericBiProb_extension_integral`), unitary tuple interpolation and path stitching (`exists_unitaryPath_interpolating_tuple`, `exists_stitched_unitaryPath_two`), and master bi-measure reconstruction of multi-observable bi-probabilities (`exists_masterBiMeasure_reconstructing_multiObsQuantumBiProb`). |
