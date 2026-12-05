# A Simple Quantum Simulation Algorithm with Near-Optimal Precision Scaling

Lean 4 (`v4.36.0`) formalization of Amir Kalev and Itay Hen,
*"A simple quantum simulation algorithm with near-optimal precision scaling"* (`arXiv:2412.10667v1`,
2024 preprint; published 2025, DOI `10.1088/2058-9565/ae075a`).

All definitions, intermediate lemmas, headline simulation accuracy theorems, circuit constructions,
physical model examples, and compiling counterexamples for minor local formula discrepancies are
proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms. Every headline algorithmic result in the paper holds
unconditionally; nine local intermediate or model-formula discrepancies in `main.tex` are
documented collegially in [Formalization Notes](#formalization-notes) with compiling counterexample
theorems and sharp repaired proofs.

## Source & Attribution

- **Title**: *A simple quantum simulation algorithm with near-optimal precision scaling*
- **Author(s)**: Amir Kalev, Itay Hen
- **Copyright**: Copyright © 2024 Amir Kalev, Itay Hen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10667 (`arXiv:2412.10667v1`, 2024 preprint); published 2025, DOI: https://doi.org/10.1088/2058-9565/ae075a
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2412_10667` and are exported via the root
module [`Papers/arxiv_2412_10667.lean`](Papers/arxiv_2412_10667/):

| Module | Paper sections | Core contents |
| :--- | :--- | :--- |
| [`DividedDiff.lean`](Papers/arxiv_2412_10667/DividedDiff.lean) | Sec. 2, App. A | Exponential divided differences `expDividedDiff`, bidiagonal matrix exponential `bidiagMatrix`, recursion, distinct-node formula, bridge to `PaperLib`'s `Lagrange.dividedDiff`, complete homogeneous symmetric polynomials, Leibniz subdivision, monotone-chain expansion. |
| [`HermiteGenocchi.lean`](Papers/arxiv_2412_10667/HermiteGenocchi.lean) | App. B | Recursive simplex average `simplexAvg`, Hermite–Genocchi identity `expDividedDiff_eq_simplexAvg`, `nodeMean`/`nodeVariance`, universal divided-difference phase error bounds. |
| [`PhaseApprox.lean`](Papers/arxiv_2412_10667/PhaseApprox.lean) | Sec. 3.2, 3.3.3 | `K`-interval phase approximation `expDividedDiffApprox`, prefix counts `prefixCount`, phase weights `phaseWeight`, indicator factorization, multinomial form, repaired `eq:alpha2` endpoint formulas, `counterexample_eq_alpha2`. |
| [`PhaseApproxBounds.lean`](Papers/arxiv_2412_10667/PhaseApproxBounds.lean) | Sec. 3.2, 3.4, App. B | Arithmetic-progression closed forms (Eqs. (38)–(40)), unconditional `norm_expDividedDiffApprox_le`, unconditional matrix-telescoping bound `norm_expDividedDiff_sub_approx_le`, and 4 compiling counterexamples to Appendix B / Eq. (7) intermediate steps. |
| [`PMR.lean`](Papers/arxiv_2412_10667/PMR.lean) | Sec. 2, 3.2, 3.3.2, 3.4 | `PMRHamiltonian`, exact PMR time-evolution expansion `PMRHamiltonian.hasSum_pmrExpansion`, interleaved step/select unitaries `PMRHamiltonian.selectUnitary_eq_interleaved_prod`, approximation and truncation spectral-norm error bounds (`PMRHamiltonian.l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2`), parameter scaling `PMRHamiltonian.exists_Q_truncation_bound` and `PMRHamiltonian.exists_K_pow_two_approx_bound`. |
| [`LCU.lean`](Papers/arxiv_2412_10667/LCU.lean) | Sec. 3.1, 3.3.1, 3.4, 3.5 | Constructive Householder state-preparation unitary `exists_unitary_prep_state`, LCU block encoding `ancillaBlock_lcuWalk`, exact OAA identity `ancillaBlock_oaaOperator` (`3 M - 4 M M† M`), OAA spectral-norm & density-matrix bounds, end-to-end `r`-step simulation accuracy `pmr_lcu_oaa_simulation_accuracy`, repaired `z`-dependent extension `zdep_lcu_block_encoding` + `counterexample_zdep_half_gamma`. |
| [`Circuits.lean`](Papers/arxiv_2412_10667/Circuits.lean) | Sec. 3.3.2, 3.3.3, App. C | Pauli-`Z` string exponential `exp_pauliZPow`, commuting sum factorization `exp_pauliZSum`, `2 m`-CNOT + 1-ancilla parity-ladder circuit `parityLadder_pauliZPow_circuit` (Fig. 3), MSB-to-LSB binary search specification `binarySearchFn_spec`, `O(κ)` active-interval endpoint computation, `counterexample_binarySearch_not_smallest`. |
| [`Examples.lean`](Papers/arxiv_2412_10667/Examples.lean) | Sec. 4.1, 4.2 | Rydberg atom Hamiltonian PMR & `O(N^2)` cost scaling + `counterexample_rydberg_factor_two`; Jordan–Wigner transformation, same-spin CAR, dipolar fermion hopping PMR & `O(N^2 d^2)` scaling + `counterexample_jw_hopping_printed`; non-degenerate joint witnesses `witness_rydberg_pmr_lcu_oaa` and `witness_dipolar_zdep_pmr`. |

### Upstream Reuse

The formalization directly reuses canonical library components rather than re-defining them:

- **`Mathlib`**: `Matrix.unitaryGroup`, `NormedSpace.exp`, `Matrix.exp_diagonal`,
  `Matrix.Norms.L2Operator`, `Matrix.kroneckerMap`, `PEquiv.toMatrix`, `EuclideanSpace`,
  `intervalIntegral`.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.l2_opNorm_one_le`,
  `Matrix.norm_apply_le_l2_opNorm`).
- **`CslibFrontier`**: `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`,
  `Cslib.Quantum.onFirst`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`,
  `Cslib.BitString.signVal`, `Cslib.BitString.add_cancel_right`,
  `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`,
  `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **`PaperLib`**: `PaperLib.Algebra.Polynomial.DividedDifference` (`Lagrange.dividedDiff`, bridged
  via `expDividedDiff_eq_lagrange_dividedDiff`).

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2412.10667v1`).

| Paper item (`main.tex` line) | Lean declaration(s) (in `Papers.arxiv_2412_10667`) |
| :--- | :--- |
| Sec. 2, Eq. `eq:PMRofH` (L85) | `PMRHamiltonian`, `PMRHamiltonian.matrix`, `PMRHamiltonian.matrix_eq_sum` |
| Sec. 2, Eqs. `eq:Uod`, `eq:Aiq`, `eq:dj` (L95–104) | `PMRHamiltonian.AOp`, `PMRHamiltonian.pmrTerm`, `PMRHamiltonian.hasSum_pmrExpansion`, `PMRHamiltonian.hasSum_pmrExpansion_AOp` |
| Sec. 3.1, Fig. 1 / LCU & OAA (L117–158) | `lcuSelectMatrix`, `lcuWalk`, `ancillaBlock_lcuWalk`, `oaaOperator`, `ancillaBlock_oaaOperator`, `oaa_exact_of_unitary`, `l2_opNorm_oaa_sub_unitary_le`, `oaa_density_matrix_bound` |
| Sec. 3.2, Eqs. `eq:leibniz-rule`, `eq:etau` (L166–174) | `expDividedDiff_add`, `expDividedDiff_split`, `expDividedDiff_subdivide` |
| Sec. 3.2, Eqs. `eq:basicApprox`, `eq:dd_approx` (L183–188) | `phaseApproxMatrix`, `expDividedDiffApprox`, `expDividedDiffApprox_eq_monChain_sum` |
| Sec. 3.2, Eqs. `eq:e-hat`, `eq:ell2s`, `eq:alpha`, `eq:e-hat2` (L199–231) | `prefixCount`, `phaseWeight`, `prod_intervalAvg_eq_prod_phaseWeight`, `expDividedDiffApprox_eq_phase_sum`, `expDividedDiffApprox_eq_multinomial_sum` |
| Sec. 3.2, Eq. `eq:alpha2` (L225) | `phaseWeight_eq_endpoints_of_lt`, `phaseWeight_eq_of_eq`, `counterexample_eq_alpha2` |
| Sec. 3.3.1, Eqs. `eq:Uod-hat`–`eqq:statePrep3` (L250–289) | `PMRHamiltonian.truncEvolution`, `PMRLcuIndex`, `lcuNormalization`, `pmrLcuState`, `norm_pmrLcuState_eq_one`, `exists_unitary_prep_state`, `pmr_lcu_block_encoding` |
| Sec. 3.3.2, Eqs. `eq:selectU`, `eq:Uik`, Fig. 2 (L314–322) | `PMRHamiltonian.stepUnitary`, `PMRHamiltonian.selectUnitary`, `PMRHamiltonian.selectUnitary_eq_interleaved_prod`, `PMRHamiltonian.approxTerm_eq_sum_selectUnitary` |
| Sec. 3.3.2, Eq. (28) & Fig. 3 (L341–356) | `exp_pauliZPow`, `exp_pauliZSum`, `parityLadderPerm_eq_list_prod`, `parityLadder_pauliZPow_circuit` |
| Sec. 3.3.3, indicator & `O(κ)` search (L363–392) | `exp_phaseWeight_eq_prod_indicator`, `binarySearchFn_prefixCount_max`, `binarySearchFn_prefixCount_min` |
| Sec. 3.4, Eq. `eq:bigApprox` & cost scaling (L394–418) | `PMRHamiltonian.l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2`, `PMRHamiltonian.l2_opNorm_truncEvolution_sub_timeEvolution_le_ln2`, `PMRHamiltonian.exists_Q_truncation_bound`, `PMRHamiltonian.exists_K_pow_two_approx_bound`, `pmr_lcu_oaa_single_step_accuracy`, `pmr_lcu_oaa_simulation_accuracy` |
| Sec. 3.5, `z`-dependent hopping (L419–433) | `complex_unit_disc_eq_avg_phases`, `stepUnitaryZDep`, `selectUnitaryZDep`, `zdep_lcu_block_encoding`, `counterexample_zdep_half_gamma` |
| Sec. 4.1, Rydberg Hamiltonian Eq. `eq:ryd` (L439–456) | `rydbergHamiltonian`, `rydbergPMR`, `rydbergPMR_matrix_eq`, `rydbergPMR_offDiagNorm`, `rydbergPMR_offDiagNorm_indep`, `rydbergPMR_quadratic_cost`, `counterexample_rydberg_factor_two` |
| Sec. 4.2, Dipolar fermions Eq. `eq:dfol` (L458–497) | `jwAnnihilation`, `jwCreation`, `jw_number_op`, `jw_anticomm_annih`, `jw_anticomm_cre_annih`, `jw_hopping_pmr_eq`, `norm_dipolarHoppingDiag_eq`, `dipolarHamiltonian`, `dipolarPMR`, `dipolarPMR_matrix_eq`, `dipolarPMR_offDiagNorm`, `counterexample_jw_hopping_printed` |
| App. A, Eqs. `eq:divideddifference2`–`eq:ts` (L528–580) | `expDividedDiff_distinct`, `expDividedDiff_eq_lagrange_dividedDiff`, `expDividedDiff_const`, `expDividedDiff_recursion`, `completeHomogeneous`, `expDividedDiff_hasSum_completeHomogeneous` |
| App. B, Eqs. `eq:b1`–(42) (L582–639) | `expDividedDiff_eq_simplexAvg`, `norm_expDividedDiff_ratio_sub_one_le`, `expDividedDiff_arithProg`, `expDividedDiffApprox_arithProg`, `expDividedDiff_div_approx_arithProg`, `norm_expDividedDiffApprox_le`, `norm_expDividedDiff_sub_approx_le` |
| App. C, Reversible binary search (L640–650) | `binarySearchFn`, `binarySearchFn_spec`, `binarySearchUnitary`, `binarySearchUnitary_action`, `counterexample_binarySearch_not_smallest` |
| Non-degenerate joint witnesses | `witness_rydberg_pmr_lcu_oaa`, `witness_dipolar_zdep_pmr` |

## Formalization Notes

Every main algorithmic theorem of `arXiv:2412.10667` — including the `O((Δt ΔE / K)^2)`
divided-difference approximation error at `Γ Δt = ln 2`, the `Q = O(log(r/ε) / log log(r/ε))` and
`K = 2^κ = O(Δt ΔE √(r/ε))` scaling, the exact LCU+OAA block-encoding accuracy, the `2 m`-CNOT
parity-ladder circuit, and the `O(N^2)` / `O(N^2 d^2)` scaling advantages for Rydberg atoms and
dipolar fermions — is proved unconditionally. While formalizing the intermediate derivations and
model formulas, we encountered nine localized discrepancies in `main.tex`;
in each case we commit both a compiling counterexample theorem under standard Lean axioms and the
sharp repaired result used downstream.

1. **Single-interval case in Eq. `eq:alpha2` (`main.tex:225–226`, `arXiv:2412.10667`)**:
   The paper writes $\alpha_s({\bf k}_q) = (\ell_{\max} - \ell_{\min} - 1) + 1/m_{\ell_{\min}} + 1/m_{\ell_{\max}}$,
   which is exact whenever $\ell_{\min} < \ell_{\max}$ (`phaseWeight_eq_endpoints_of_lt`), but when
   a node $s$ lies in a single active interval ($\ell_{\min} = \ell_{\max} = \ell_0$) the formula
   evaluates to $-1 + 2/m_{\ell_0}$ instead of $1/m_{\ell_0}$. We prove `counterexample_eq_alpha2`
   (for $q = 2, K = 3, {\bf k} = (0, 0), s = 1$, where $m_0 = 3$, giving $-1/3 \neq 1/3$) and the
   exact single-interval companion `phaseWeight_eq_of_eq`.

2. **Exponent typo `$K^2$` inside the square in Eq. (7) and Eq. `eq:bigApprox` (`main.tex:131, 403`, `arXiv:2412.10667`)**:
   The displayed formulas write $(\Delta t\,\Delta E / (2 K^2))^2$ (scaling as $K^{-4}$), whereas
   the derivation and scaling discussion use $K^{-2}$, i.e., $(\Delta t\,\Delta E / (2 K))^2$.
   We prove `counterexample_eq_5_28_k_fourth` (at $q = 1, K = 4, \Delta t = 1, \Delta E = 1$) showing
   the $1/K^4$ bound fails, and prove the exact $1/K^2$ bound `norm_expDividedDiff_sub_approx_le`.

3. **Variance maximization on arithmetic progressions in Appendix B (`main.tex:598–606`, `arXiv:2412.10667`)**:
   Appendix B assumes that equally spaced energies $E_j = j\,\Delta E$ maximize the approximation
   error $|e^{-i \Delta t [E_0,\dots,E_q]} - \widehat{e}^{-i \Delta t [E_0,\dots,E_q]}|$ subject to
   $|E_{j+1} - E_j| \le \Delta E$. At resonance ($\Delta E = 2\pi, \Delta t = 1, q = 1, K = 2$), the
   arithmetic-progression error vanishes while a smaller-gap tuple $(0, \pi)$ has nonzero error
   (`counterexample_arithProg_not_maximizer`). We bypass this heuristic completely via an
   unconditional bidiagonal matrix-telescoping proof (`norm_expDividedDiff_sub_approx_le`) valid for
   all real tuples $(E_0, \dots, E_q)$ with $|E_{j+1} - E_j| \le \Delta E$.

4. **Reversed trigonometric inequality in Appendix B Eq. (41) (`main.tex:624`, `arXiv:2412.10667`)**:
   The middle step of Eq. (41) bounds $|\widehat{e}|$ using $1/|\sin \theta| \le 1/|\theta|$, which
   is reversed since $|\sin \theta| \le |\theta|$ (`counterexample_eq_41_middle_step` at $\theta = 1/2$).
   The final inequality $|\widehat{e}^{-i\tau [E_0,\dots,E_q]}| \le |\tau|^q / q!$ itself holds
   unconditionally for all real tuples and is proved directly in `norm_expDividedDiffApprox_le`.

5. **Missing factor of $q$ in Appendix B Eq. (42) (`main.tex:637`, `arXiv:2412.10667`)**:
   Eq. (42) writes $1 - (\sin \theta / \theta)^q \le \theta^2$ with a $q$-independent right-hand side;
   however, $1 - (\sin \theta / \theta)^q \approx (q / 6) \theta^2$ exceeds $\theta^2$ once $q \ge 7$
   (`counterexample_eq_42_q_independent` at $q = 8, K = 2, \Delta t = 1, \Delta E = 2/5$). Using the
   exact factor $q / 6$ (`norm_expDividedDiff_sub_approx_le`), summing over $q \ge 0$ at
   $\Gamma \Delta t = \ln 2$ gives $\sum_{q \ge 0} \frac{(\ln 2)^q}{q!} \frac{q}{6}
   (\frac{\Delta t\,\Delta E}{2 K})^2 = \frac{\ln 2}{12} (\frac{\Delta t\,\Delta E}{K})^2 \le
   \frac{1}{2} (\frac{\Delta t\,\Delta E}{K})^2$, so the headline operator-norm bound
   `PMRHamiltonian.l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2` holds unconditionally with a
   sharper constant ($\ln 2 / 12 \approx 0.0578 < 1/2$).

6. **Double-halving $\Gamma \Delta t \to \Gamma \Delta t / 2$ in Section 3.5 (`main.tex:433`, `arXiv:2412.10667`)**:
   Section 3.5 adds $Q$ ancilla qubits in $|+\rangle$ to average the two unit-modulus phases
   $w = (e^{i(\theta+\phi)} + e^{i(\theta-\phi)})/2$, and also suggests replacing
   $\Gamma \Delta t \to \Gamma \Delta t / 2$ in the state-preparation routine. Since the $Q$ qubits
   in $|+\rangle$ already contribute the $(1/2)^q$ averaging weight to each order-$q$ term, also
   halving $\Gamma \Delta t$ shrinks the normalization $s = \sum_{q=0}^Q (\ln 2 / 2)^q / q! \le
   \sqrt{2} < 2$ for every $Q$ (`counterexample_zdep_half_gamma`). Keeping $\Gamma \Delta t$
   unchanged in `pmrZDepState` yields the exact block-encoding `zdep_lcu_block_encoding` with
   $s \approx 2$ preserved.

7. **Largest vs. smallest index in Appendix C (`main.tex:641`, `arXiv:2412.10667`)**:
   Appendix C describes its MSB-to-LSB binary search circuit (setting bit $j$ iff $s \ge f(x)$) as
   finding the *smallest* index $x_*$ such that $s \ge f(x_*)$. Because it greedily sets bits
   whenever $f(\mathrm{acc} + 2^r) \le s$, it actually returns the *largest* index
   $x_* \in [0, 2^\kappa - 1]$ with $f(x_*) \le s$ (`binarySearchFn_spec`), which is disproved as
   the smallest index on $\kappa = 2, f = (0, 2, 5, 7), s = 3$ where $x_* = 1 > 0$
   (`counterexample_binarySearch_not_smallest`). Running the circuit on $s$ directly yields
   $\ell_{\max}$ (`binarySearchFn_prefixCount_max`), and running it on $s - 1$ (with $\ell_{\min} = 0$
   for $s = 0$) yields $\ell_{\min}$ (`binarySearchFn_prefixCount_min`).

8. **Omitted factor of $1/2$ in Rydberg PMR `D_i` (`main.tex:446` vs. `454`, `arXiv:2412.10667`)**:
   Eq. `eq:ryd` defines $H_{\mathrm{Ryd}} = \frac{1}{2} \sum_i (\Omega_i X_i - \delta Z_i) +
   \sum_{i<j} V_{ij} n_i n_j$, so the exact PMR off-diagonal coefficients are
   $D_i = (\Omega_i / 2)\,\mathbf{1}$ with $\Gamma = \frac{1}{2} \sum_i |\Omega_i| = \frac{1}{2} N \Omega$,
   whereas line 454 writes $D_i = \Omega_i\,\mathbf{1}$ and $\Gamma = N \Omega$. We prove
   `counterexample_rydberg_factor_two` (for $N = 1, \Omega = 2$) and formalize the exact PMR
   representation (`rydbergPMR_matrix_eq`, `rydbergPMR_offDiagNorm`, `rydbergPMR_quadratic_cost`),
   preserving $M = N$, $M \Gamma = O(N^2)$, and complete independence of $\delta$ and $C_6$.

9. **Missing $(I - Z_{i\sigma} Z_{j\sigma})$ factor in dipolar-fermion hopping `D_{ijσ}` (`main.tex:464, 472, 495`, `arXiv:2412.10667`)**:
   Under the paper's Jordan–Wigner mapping $c_{j\sigma} = (\prod_{k<j} Z_{k\sigma})(X_{j\sigma} - i Y_{j\sigma})/2$
   with $c_{j\sigma}^\dagger c_{j\sigma} = (I + Z_{j\sigma})/2$, the exact Hermitian hopping term
   for $i < j$ is $-t_{\mathrm h}(c_{i\sigma}^\dagger c_{j\sigma} + c_{j\sigma}^\dagger c_{i\sigma}) =
   \frac{1}{2} t_{\mathrm h} (\prod_{i < k < j} Z_{k\sigma})(I - Z_{i\sigma} Z_{j\sigma}) X_{i\sigma} X_{j\sigma}$
   (`jw_hopping_pmr_eq`), with max-norm $|t_{\mathrm h}|$ (`norm_dipolarHoppingDiag_eq`),
   $M = 2 |E|$ (summing over both spins $\sigma \in \{\uparrow, \downarrow\}$), and
   $\Gamma = 2 |E|\,|t_{\mathrm h}|$. The printed formula $D_{ij\sigma} = -\frac{1}{4} t_{\mathrm h}
   \prod_{k=i}^{j-1} Z_{k\sigma}$ on line 495 omits $(I - Z_{i\sigma} Z_{j\sigma})$ and therefore
   fails to annihilate $|00\rangle$ and $|11\rangle$ (`counterexample_jw_hopping_printed` for
   $N = 2$). The exact PMR representation (`dipolarPMR_matrix_eq`, `dipolarPMR_offDiagNorm`) retains
   the paper's $O(N^2 d^2)$ scaling and complete independence of $U$ and $C_{\mathrm{dd}}$.
