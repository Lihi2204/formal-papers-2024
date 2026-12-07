# Formalization of arXiv:2408.03086v3

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A generalization of the Choi isomorphism with application to open quantum systems*
- **Author(s)**: Heinz-Jürgen Schmidt
- **Copyright**: Copyright © 2026 Heinz-Jürgen Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03086 (`arXiv:2408.03086v3`); DOI: https://doi.org/10.1515/zna-2026-0002; *Zeitschrift für Naturforschung A*, vol. 81, no. 7, 2026, pp. 601–617
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes *"A generalization of the Choi isomorphism with application to open quantum systems"* (`GCI_8.tex`, `arXiv:2408.03086v3`) in Lean 4 strictly inside `namespace Papers.arxiv_2408_03086`. All mathematical results, constructions, counterexamples, and repaired statements are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axiomatizations.

## Module Map

| File | Scope |
| --- | --- |
| `Papers/arxiv_2408_03086.lean` | Top-level barrel module re-exporting all 14 submodules |
| `Papers/arxiv_2408_03086/Basic.lean` | Hilbert–Schmidt inner product, matrix units, operator cones, tensor identification, partial traces |
| `Papers/arxiv_2408_03086/Defs.lean` | Superoperator adjoint, complete positivity, Choi / GKS / dPJ / PS / PSKH / FC / open-system maps, $N = 2$ benchmarks |
| `Papers/arxiv_2408_03086/ChoiIsomorphism.lean` | Secs. 2–3: transposition non-CP counterexample, Kraus representation, Choi isomorphism & Choi matrix |
| `Papers/arxiv_2408_03086/GKSIsomorphism.lean` | Sec. 4: GKS isomorphism, conversion-tensor counterexample & repair, basis covariance, Theorem 2, Pauli channel |
| `Papers/arxiv_2408_03086/IsomorphismComparison.lean` | Sec. 5: $N = 2$ benchmarks, Figure 1 (`CE.eps`) and , dPJ, Paulsen–Shultz, PSKH, Frembs–Cavalcanti |
| `Papers/arxiv_2408_03086/TimeDependentGKS.lean` | Subsec. 6.1: CPTP evolutions, time-local GKS generator, trace-annihilation characterizations, adjoint multiplication law, GKS matrix ODE |
| `Papers/arxiv_2408_03086/TimeDependentLindblad.lean` | Subsec. 6.2 (part 1): open-system CPTP map, adapted ONBs, normalized auxiliary operator, non-diagonal GKSL form, principal submatrix |
| `Papers/arxiv_2408_03086/LindbladEquivalence.lean` | Subsec. 6.2 (part 2): spectral diagonalization, submatrix reconstruction, two-way Lindblad equivalence, $N = 2$ witnesses |
| `Papers/arxiv_2408_03086/SecondOrderExpansion.lean` | Subsec. 6.3 (part 1): pair-indexed environment basis, tripartite Hamiltonian expansion, $O(t^2)$ Peano Taylor expansions |
| `Papers/arxiv_2408_03086/SecondOrderGKS.lean` | Subsec. 6.3 (part 2): exact $g_0, g_1, g_2$ coefficients, dissipative Gram matrix $D$, submatrix PSD |
| `Papers/arxiv_2408_03086/PerturbationPositivity.lean` | Subsec. 6.3 (part 3): Rayleigh–Schrödinger perturbation equations and repaired second-order eigenvalue shift |
| `Papers/arxiv_2408_03086/QuadraticPositivity.lean` | Subsec. 6.3 (part 4): Schrödinger unitarity, exact quadratic-form identity, $O(|t|^3)$ and $D > 0$ positivity results |
| `Papers/arxiv_2408_03086/PauliUnitaryCounterexamples.lean` | Subsec. 6.3 (part 5): explicit single-qubit unitary counterexamples for Subsec. 6.3 |
| `Papers/arxiv_2408_03086/MixedEnvAndSemigroups.lean` | Subsec. 6.3 & Sec. 7: spectral mixed-$\rho_E(0)$ lift and second-order semigroup comparisons |

## Scope

- **Canonical carriers**: Reuses `PaperLib.Analysis.OperatorSpace.Choi` and `TauCeti` matrix-order / Pauli / partial-trace / spectral infrastructure on finite-dimensional complex Hilbert spaces `H`, `H_E`.
- **Axiom hygiene**: Every declaration in `Papers.arxiv_2408_03086` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of `GCI_8.tex` (`arXiv:2408.03086v3`), nine printed formulas and remarks required counterexamples and sharp repairs under the paper's standing assumptions:

1. **Conversion tensor $\Gamma^{\delta\gamma\sigma\tau}$ (`GCI_8.tex:616-620`, , `arXiv:2408.03086v3`)**:
   - *Printed formula*: $\Gamma^{\delta\gamma\sigma\tau} = \mathrm{Tr}(F_\delta F_\sigma^* F_\gamma^* F_\tau)$.
   - *Observation*: With this index ordering, $\sum_{\sigma,\tau} \Gamma^{\delta\gamma\sigma\tau} M_{\sigma\tau}$ need not equal $g^{\delta\gamma}$ or produce a Hermitian matrix for Hermiticity-preserving superoperators.
   - *Counterexamples*: `Papers.arxiv_2408_03086.erratum_1_gksGammaPrinted_counterexample` (fails on $X \mapsto E_{01} X E_{01}^*$ on $\mathbb{C}^2$) and `Papers.arxiv_2408_03086.erratum_1_gksGammaPrinted_not_isHermitian` (non-Hermitian output on a CP map).
   - *Repair*: `Papers.arxiv_2408_03086.gksGammaTensor` ($\mathrm{Tr}(F_\gamma F_\tau^* F_\delta^* F_\sigma)$) and `Papers.arxiv_2408_03086.gksMatrix_eq_sum_gksGammaTensor_mul_superOpMatrix`.

2. **Paulsen–Shultz codomain dimension (`GCI_8.tex:873-876`, , `arXiv:2408.03086v3`)**:
   - *Printed formula*: $\mathrm{PS} : L(L(\mathbb{C}^N), L(\mathbb{C}^M)) \to \mathbb{C}^N \otimes \mathbb{C}^M$.
   - *Observation*: Each summand $F_\alpha \otimes \mathcal{E}(F_\alpha)$ lies in $L(\mathbb{C}^N) \otimes L(\mathbb{C}^M)$ (dimension $N^2 M^2$), whereas $\mathbb{C}^N \otimes \mathbb{C}^M$ has dimension $NM \neq N^2 M^2$ whenever $NM > 1$.
   - *Counterexamples*: `Papers.arxiv_2408_03086.erratum_2_ps_dimension_mismatch` and `Papers.arxiv_2408_03086.erratum_2_ps_dimension_mismatch_general`.
   - *Repair*: `Papers.arxiv_2408_03086.psOp` and `Papers.arxiv_2408_03086.psEquiv` targeting $(H_1 \to_{\mathbb{C}} H_1) \otimes_{\mathbb{C}} (H_2 \to_{\mathbb{C}} H_2)$.

3. **Adjoint basis multiplication identity (`GCI_8.tex:1114-1117`, , `arXiv:2408.03086v3`)**:
   - *Printed formula*: $F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu$.
   - *Observation*: Omitting the adjoint on $F_\mu$ fails when the basis contains non-Hermitian elements such as off-diagonal matrix units.
   - *Counterexample*: `Papers.arxiv_2408_03086.erratum_3a_multFastFast_counterexample` on $\mathbb{C}^2$ in `matrixUnitBasis`.
   - *Repair*: `Papers.arxiv_2408_03086.star_comp_star_eq_sum_gksMultTensor` ($F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu^*$).

4. **Normalization factor in Lindblad auxiliary operator (`GCI_8.tex:1182-1183`, , `arXiv:2408.03086v3`)**:
   - *Printed formula*: $F(t) := \sum_{1 \le \alpha < N^2} \mathsf{k}^{\alpha 0}(t) F_\alpha =: \widetilde{G}(t) - \mathrm{i}H(t)$, omitting the $1/\sqrt{N}$ factor appearing in  and .
   - *Observation*: Without $1/\sqrt{N}$, the linear commutator/anticommutator terms in  are scaled by $\sqrt{N}$ relative to $\mathcal{K}(t)$.
   - *Counterexample*: `Papers.arxiv_2408_03086.erratum_3b_lindbladAuxFPrinted_counterexample` on `EuclideanSpace ℂ (Fin 2)` ($\sqrt{2}$ discrepancy).
   - *Repair*: `Papers.arxiv_2408_03086.lindbladAuxF` (including $1/\sqrt{N}$) and `Papers.arxiv_2408_03086.apply_eq_commutator_add_anticommutator_add_sum`.

5. **Right adjoint in Lindblad submatrix reconstruction (`GCI_8.tex:1252-1255`, , `arXiv:2408.03086v3`)**:
   - *Printed formula*: $\mathsf{k}(t) := W(t)\Delta(t)W(t)$.
   - *Observation*: Without the right adjoint $W(t)^*$, $W\Delta W$ need not be Hermitian even for unitary $W$ and real diagonal $\Delta$.
   - *Counterexample*: `Papers.arxiv_2408_03086.erratum_3c_reconk_printed_counterexample` on `Fin 3`.
   - *Repair*: `Papers.arxiv_2408_03086.reconstructLindbladSubmatrix` ($W\Delta W^*$) and `Papers.arxiv_2408_03086.lindbladSubmatrix_eq_eigenvectorUnitary_mul_diagonal`.

6. **Negation-symmetric integer indexing of environment matrix units (`GCI_8.tex:1297-1304`, , `arXiv:2408.03086v3`)**:
   - *Printed construction*: Re-indexes $(|i\rangle\langle j|)_{0 \le i,j < M}$ over $[-\lfloor M^2/2\rfloor, \lfloor M^2/2\rfloor] \cap \mathbb{Z}$ with $E_0 = |0\rangle\langle 0|$ and $E_{-\gamma} = E_\gamma^*$.
   - *Observation*: No negation-invariant finite subset of $\mathbb{Z}$ containing $0$ has even cardinality $M^2$ when $M$ is even, and for every $M \ge 2$ the $M$ diagonal fixed points $|i\rangle\langle i|$ of $(\cdot)^*$ cannot match the single fixed point $0$ of $\gamma \mapsto -\gamma$.
   - *Counterexamples*: `Papers.arxiv_2408_03086.erratum_4_even_dim_no_neg_invariant_int_finset`, `Papers.arxiv_2408_03086.erratum_4_even_dim_intervals_not_neg_invariant`, and `Papers.arxiv_2408_03086.erratum_4_matrixUnits_no_int_conj_reordering`.
   - *Repair*: `Papers.arxiv_2408_03086.envBasis` indexed by ordered pairs `p : ιE × ιE` with involution `Prod.swap` (`Papers.arxiv_2408_03086.envBasis_swap`).

7. **Rayleigh–Schrödinger orthogonality and second-order eigenvalue shift (`GCI_8.tex:1634-1659`, , , `arXiv:2408.03086v3`)**:
   - *Printed claim*: For $\epsilon_0 = 0$, $\langle \varphi_0^{(i)} \mid g_1 \mid \varphi_0 \rangle = 0$ for all $0 < i < N^2$, yielding $\epsilon_2 = \langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$.
   - *Observation*:  fails on the $N$-eigenvector $\varphi_0^{(i)} = \delta_0$ whenever $S := \sum_\beta (h^\beta + v^{\beta,(i_0,i_0)}) \varphi_0^\beta \neq 0$, giving $\varphi_1^{\mathrm{none}} = -\mathrm{i} S / \sqrt{N}$ and a nonzero cross term $\langle \varphi_0 \mid g_1 \mid \varphi_1 \rangle = -|S|^2$ that cancels the coherent rank-one part of $\langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$.
   - *Counterexample*: `Papers.arxiv_2408_03086.erratum_5a_eigent1b_and_eigent2b_counterexample` on `EuclideanSpace ℂ (Fin 2)` with $S(t) = \exp(-\mathrm{i} t F_1)$, where $\langle \delta_0 \mid g_1 \mid \varphi_0 \rangle = \mathrm{i}\sqrt{2} \neq 0$ and $\epsilon_2 = 0 \neq 1 = \langle \varphi_0 \mid g_2 \mid \varphi_0 \rangle$.
   - *Repair*: `Papers.arxiv_2408_03086.rayleighSchrodinger_firstOrder` and `Papers.arxiv_2408_03086.perturbed_eigenvalue_secondOrder_repaired` proving $\langle \varphi_0 \mid g_1 \mid \varphi_1 \rangle = -|S|^2$ and $\epsilon_2 = \langle \varphi_{0,\mathrm{some}} \mid D \mid \varphi_{0,\mathrm{some}} \rangle \ge 0$.

8. **Positive semidefiniteness of the truncated quadratic GKS matrix (`GCI_8.tex:1588-1591`, , `arXiv:2408.03086v3`)**:
   - *Printed claim*: $Q(t) = g_0 + t g_1 + t^2 g_2 \ge 0$ near $t = 0$ unconditionally for open-system Schrödinger evolutions.
   - *Observation*: Omitting the $O(t^3)$ remainder can violate positive semidefiniteness at order $O(t^4)$ when $D = 0$ and $(g_2)_{00} < 0$.
   - *Counterexample*: `Papers.arxiv_2408_03086.erratum_5b_quadratic_gks_not_posSemidef` on $S(t) = \exp(-\mathrm{i} t F_1)$ ($\langle w(t) \mid Q(t) \mid w(t) \rangle = -t^4/2 < 0$ for all $t \neq 0$).
   - *Repair*: `Papers.arxiv_2408_03086.quadratic_gks_quadForm_eq`, `Papers.arxiv_2408_03086.quadratic_gks_asymptotic_posSemidef` ($Q(t) + C|t|^3\mathbbm{1} \ge 0$), `Papers.arxiv_2408_03086.quadratic_gks_posSemidef_of_dissipative`, `Papers.arxiv_2408_03086.quadratic_gks_posDef_of_dissipative` (strict $D > 0$ sufficient condition), and mixed-environment extensions in `MixedEnvAndSemigroups.lean`.

9. **Second-order GKS term and semigroup property (`GCI_8.tex:199-202, 1668-1670`, , , `arXiv:2408.03086v3`)**:
   - *Printed remark*: In a dynamical semigroup approximation $\rho'(t)$ is constant so $\rho''(t) = 0$, and a nonzero $g_2 t^2$ term corresponds to violating the semigroup property.
   - *Observation*: A smooth semigroup $\mathcal{V}'(t) = \mathcal{L}\mathcal{V}(t)$ with $\mathcal{V}(0) = \mathrm{id}$ satisfies $\mathcal{V}''(0) = \mathcal{L}^2$ and $g_2 = \frac{1}{2} G(\mathcal{L}^2)$, which is already nonzero for unitary semigroups.
   - *Counterexample*: `Papers.arxiv_2408_03086.semigroup_nonvanishing_gksSecondOrder_witness` (unitary semigroup on $\mathbb{C}^2$ with $g_2 = \mathrm{diag}(-1, 1, 0, 0) \neq 0$).
   - *Repair*: `Papers.arxiv_2408_03086.semigroup_secondDeriv_eq_sq`, `Papers.arxiv_2408_03086.non_semigroup_of_dissipativeGramMatrix_ne_zero`, and `Papers.arxiv_2408_03086.non_semigroup_openSystem_n2_m2_witness` identifying a nonzero dissipative Gram matrix $D \neq 0$ (deviating $g_2$ from $\frac{1}{2} G(\mathcal{V}'(0)^2)$) as the genuine second-order semigroup obstruction.
