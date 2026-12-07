# Sub-Ballistic Operator Growth in Spin Chains with Heavy-Tailed Random Fields (`arXiv:2409.17242v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sub-ballistic operator growth in spin chains with heavy-tailed random fields*
- **Author(s)**: Christopher L. Baldwin
- **Copyright**: Copyright © 2025 Christopher L. Baldwin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17242 (`arXiv:2409.17242v2`); DOI: https://doi.org/10.1103/PhysRevB.111.184204; arXiv cond-mat.dis-nn (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Upstream Foundations

- `PaperLib.LinearAlgebra.SpinChain.Basic`: finite-chain Hilbert space `SpinChainSpace N d`, bounded operator algebra `SpinChainOp N d`, local embeddings `embedSubsetOp` / `embedSiteOp`, matrix-element support predicate `IsSupportedOn`, and discrete Weyl operator strings `weylUnitary`.
- `PaperLib.LinearAlgebra.SpinChain.Superoperator`: normalized partial-trace channel `partialTraceChannel` and support projection superoperator `projSuperop` ($\mathcal{P}_\omega$), with operator-norm bound $\lVert \mathcal{P}_\omega(A) \rVert \le 2 \lVert A \rVert$, commutator absorption, and product-unitary conjugation invariance.
- `PaperLib.LinearAlgebra.SpinChain.Dynamics`: Liouvillian generator `liouvillian`, left-ordered Schrödinger/Heisenberg propagators (`schrodingerProp`, `backwardSchrodingerProp`, `heisenbergEvol`, `superProp` via `TauCeti.dysonSeriesLeft`), time-reversal equivalence `heisenbergEvol_eq_superProp_rev`, Duhamel formula `superProp_duhamel`, and closed-subspace invariance `superProp_mem_of_closed_invariant`.
- `PaperLib.LinearAlgebra.SpinChain.LiebRobinson`: nearest-neighbor spin-chain structure `NearestNeighborChain`, spread weights `lrWeight` / `lrRevWeight`, field-removal unitary `fieldRemovalUnitary`, conventional factorial and exponential Lieb–Robinson bounds (`liebRobinson_factorial`, `liebRobinson_exp`), and linear-response commutator inequality (`liebRobinson_linearResponse`).
- `TauCeti.Probability.Distributions.{Binomial.Basic,Pareto.Basic}` and `PaperLib.Probability.Concentration.MultiplicativeChernoff`: Binomial sum law for independent Bernoulli indicators, Pareto tail formulas, and multiplicative Chernoff tail bounds.

## Module Structure & Source Correspondence

- `Papers/arxiv-2409.17242.lean`: umbrella export module.
- `Papers/arxiv-2409.17242/Defs.lean`: spectral eigenbases `localEigBasis`, eigenvalues `localEigval`, rank-1 orthogonal eigenprojectors `localEigproj`, the $C^1$ nearest-neighbor disordered spin-chain structure `DisorderedSpinChain N d` (Eqs. (1)–(3), (25)), coercion `toNearestNeighborChain`, embedded projectors `siteProj`, horizon-$T$ time reversal `DisorderedSpinChain.reverse` (`[Heisenberg_note]`), normalized Hilbert–Schmidt trace inner product `hsInner` and all four superoperator evolution differential equations (`hsInner_superProp_adjoint`, `superProp_deriv_eqns`, Eq. (8)), and tensor-product operator strings `operatorString` with exact string-projection identity `projSuperop_operatorString_eq` (Sec. II.B, Eqs. (5)–(6)).
- `Papers/arxiv-2409.17242/Hamiltonian.lean`: spectral expansion of `siteFieldUnitary`, forward field-removed Hamiltonian `transformedHamiltonian`, decomposition $\overline{H}(s) = \overline{H}_{\mathrm{fix}, j}(s) + \overline{H}_{\mathrm{osc}, j}(s)$ (`transformedHamiltonian_eq_fixed_add_osc`, Eqs. (27)–(29)), projected block operators `blockTerm` and derivatives `blockTermDeriv`, and operator-norm / derivative bounds (`norm_oscHamiltonian_le`, `norm_blockTerm_le`, `norm_blockTermDeriv_le`, Eqs. (30), (33)).
- `Papers/arxiv-2409.17242/ConservedSpin.lean`: rank-1 site-$j$ projector commutation (`siteProj_mul_comm_of_inter_subset_singleton`, Eqs. (45)–(47)), closed spin-$j$-conserved left subspace `conservedLeftSubmodule`, generator invariance `liouvillian_fixedHamiltonian_mem_conservedLeft` (Eqs. (43)–(44)), first-order Euler iterates `fixedEulerStep`, vanishing projection `projSuperop_fixedEulerStep_eq_zero`, projection-error bound `norm_projSuperop_superProp_fixedHamiltonian_le_euler` (Eqs. (42a)–(42b)), operator-norm Euler convergence `tendsto_fixedEulerStep` as $\Delta t = t / m \to 0$, and exact continuous-time no-spreading `projSuperop_superProp_fixedHamiltonian_eq_zero` (Sec. III.B).
- `Papers/arxiv-2409.17242/LocalInequality.lean`: differential and Duhamel interaction-picture identities (`hasDerivAt_fixedHamiltonian_interaction_picture`, `transformed_superProp_duhamel_eq`, Eqs. (31)–(32)), block-Hamiltonian commutator `blockCommOp` supported on $[j-2, j+2]$ with bound $\le 16 J^2$ (`norm_blockCommOp_le`, Eq. (36)), integration by parts and Liouvillian Jacobi simplification (`transformed_superProp_ibp_eq`, `projSuperop_transformed_superProp_ibp_eq`, Eqs. (34)–(38)), sharper local obstacle inequalities (`transformedWeight_obstacle_le_split`, `transformedWeight_obstacle_le`, `transformedWeight_obstacle_le_of_lt`, Eqs. (39)–(40)), and nested integral iteration across $n$ spaced obstacles (`transformedWeight_le_factorial_of_obstacles`, `transformedWeight_le_exp_of_obstacles`, Eqs. (41a)–(41b)).
- `Papers/arxiv-2409.17242/ObstacleCounting.lean`: i.i.d. power-law random field model `PowerLawFieldModel` (Eq. (4)), existence of typical scale $h_0 > 0$ (`exists_typicalScale`, Eq. (26)), obstacle indicator and count `obstacleCount` with exact Binomial law `hasLaw_obstacleCount`, Binomial PMF `measureReal_obstacleCount_eq` (Eq. (49a)), and exact Bochner expectation `integral_obstacleCount_eq` / `integral_obstacleCount_rpow_eq`, multiplicative Chernoff concentration and Borel–Cantelli almost-sure convergence `obstacleCount_ratio_tendsto_one_ae` and `obstacleCount_div_integral_tendsto_one_ae` ($n(r) / \mathbb{E}[n(r)] \to 1$, Eq. (48)), eventual lower bound `obstacleCount_eventually_ge_ae` (Eq. (50)), and disjoint-block strong-obstacle existence `ae_exists_strongObstacle_along_seq`.
- `Papers/arxiv-2409.17242/GaugeEquivalence.lean`: single-qubit Pauli operators (`pauliZLocal`, `pauliXLocal`), interaction-picture gauge equivalences between fieldless and strong-field bounded-norm spin chains (`fieldless_gauge_equivalence`, `fieldless_gauge_equivalence_horizon`), explicit continuous fieldless SWAP-tent chain `ballisticSwapChain` with exact ballistic spread weight `lrWeight_ballisticSwapChain_eq_one`, and `no_subballistic_bound_without_deriv_bound` proving that sub-ballistic Lieb–Robinson bounds fail when bounded time derivatives are omitted (Sec. IV & `[Alexey_note]`).
- `Papers/arxiv-2409.17242/MainTheorem.lean`:
  - `subballistic_lr_bound_explicit_ae`: explicit almost-sure sub-ballistic Lieb–Robinson bound in both additive and front-factored forms for $\beta \in (0, 1/\alpha)$ (Eq. (51)).
  - `subballistic_stretched_exp_bound_ae`: main theorem establishing stretched-exponential suppression $f_x(y, t) \le 4 \lVert A_x \rVert \exp(-C' |y - x|^\gamma)$ for $\alpha < 1$, any $z \in [1, 1/\alpha)$ (including $z = 1$), any $\gamma < (1 - \alpha z)/(1 - \alpha)$, and any $v > 0$, with $C' = \mathrm{stretchedExpConst}\,F > 0$ depending solely on the field distribution (Eqs. (52)–(54)).
  - `subballistic_linear_response_ae` and `subballistic_linear_response_state_ae`: pure-state and general state/ensemble linear-response commutator bounds under heavy-tailed random fields (Eqs. (11)–(12) + Eq. (54)).
  - `impossibility_of_ballistic_growth_ae`, `impossibility_of_diffusive_growth_ae`, `impossibility_of_finite_exponent_for_small_alpha_ae`, and `phase_diagram_impossibility_ae`: headline impossibility of ballistic growth ($\alpha < 1$), diffusive growth ($\alpha < 1/2$), arbitrary finite exponents at small $\alpha$, and full phase-diagram impossibility for $z < \max\{1/\alpha, 1\}$ across all $\alpha > 0$ (Abstract, Fig. 1, Sec. IV).
  - `critical_subsequence_step_ae`, `critical_subsequence_bound_ae`, and `exists_critical_subsequence_ae`: zero-generalized-velocity infinite-subsequence bounds along a single strictly increasing random site sequence at $z = 1/\alpha$ for every $\alpha > 0$, including $\alpha = 1$ (Eq. (55)).
  - `exists_nonvacuous_pareto_spinChain_witness`, `exists_nonvacuous_diffusive_pareto_witness`, and `exists_heavy_tail_ballistic_without_deriv_bound`: concrete non-vacuous qubit Pauli-$X X$ / Pauli-$Z$ spin-chain witnesses coupled to i.i.d. $\mathrm{Pareto}(1, 1/2)$ ($\alpha = 1/2$, ruling out super-diffusive $z = 3/2$) and $\mathrm{Pareto}(1, 1/3)$ ($\alpha = 1/3$, ruling out diffusive $z = 2$) random fields, together with exact ballistic transport when the bond derivative bound is dropped.

### Author Notes Formalized

All definitions, operator-string projector identities, intermediate operator-norm and
integration-by-parts equalities, conserved-spin Euler and continuous-time invariance arguments,
Binomial concentration and Borel–Cantelli steps, sub-ballistic Lieb–Robinson and linear-response
bounds, critical-exponent subsequence bounds, and Section IV gauge-equivalence / derivative-bound
necessity arguments formalize as stated under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), incorporating the author's smooth-Hamiltonian note (`[time_derivative_note]`),
asymptotic-ratio note (`[notation_note]`), horizon-$T$ time-reversal note (`[Heisenberg_note]`),
right-most obstacle starting-step note (`[iteration_note]`), and derivative-necessity note
(`[Alexey_note]`).

## Formalization Notes

No errata were encountered in the compiled LaTeX source.
