# Out-of-Domain Generalization in Dynamical Systems Reconstruction (`arXiv:2402.18377v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, lemmas, corollaries, benchmark
vector fields, and errata counterexamples from `main.tex`
(`arXiv:2402.18377v2`), verified with zero `sorry`s strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2402_18377`.

## Source & Attribution

- **Title**: *Out-of-Domain Generalization in Dynamical Systems Reconstruction*
- **Author(s)**: Niclas Göring, Florian Hess, Manuel Brenner, Zahra Monfared, Daniel Durstewitz
- **Copyright**: Copyright © 2024 Niclas Göring, Florian Hess, Manuel Brenner, Zahra Monfared, Daniel Durstewitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18377 (`arXiv:2402.18377v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions and claims in `main.tex` (Sections 2–4 and
  Appendices A–E) are formalized, including repaired hypotheses and explicit counterexamples where
  stated hypotheses are insufficient (see [Formalization Notes](#formalization-notes)). Empirical benchmark survey
  counts, plots, numerical training experiments, and hyperparameter tables (Tables A1–A5) are
  outside formal proof scope, though the underlying loss/model formulas (`shPlrnnStep`,
  `reservoirStep`, `reservoirReadout`, `trajectoryMseLoss`, `reservoirReadout_ls_optimal`,
  `minimaBallVolumeLog`, `minimaVolumeLogEstimate`) and benchmark vector fields (`duffingVF`,
  `lorenzLikeVF`, `polyCycleVF`, `trigPolyCycleVF`) are formalized.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Basics.lean`](Papers/arxiv_2402_18377/Basics.lean) | Sec. 2.1–3.3, Appx. B.1, D.2, D.6 | `occupationMeasure`, `slicedWassersteinOne`, `IsAttractor`, `IsMultistableDecomposition`, `statisticalError`, `lyapunovExponent`, `topologicalAgreeIndicator`, `topologicalError`, `IsStrictlyLearnableStat`, `IsStrictlyLearnableStatAllHorizons`, `IsStrictlyLearnableTop`, `learnabilityDistribution`, `IsPhysicalMeasure`, `IsTopologicallyEquivalent`, `paramFunctionMap`, `shPlrnnStep`, `reservoirStep`, `reservoirReadout`, `trajectoryMseLoss` |
| [`Sensitivity.lean`](Papers/arxiv_2402_18377/Sensitivity.lean) | Sec. 3.2 Thm. 3.3, Appx. E.1 | `statisticalError_missingAttractor_case1`, `statisticalError_missingAttractors_multi`, `statisticalError_spuriousAttractor_case2`, `topologicalError_missingAttractor_case1_le_of_sep`, `topologicalError_spuriousAttractor_case2_le_of_sep`, integral MVT & density lemmas |
| [`StrongPrior.lean`](Papers/arxiv_2402_18377/StrongPrior.lean) | Sec. 4.1 Thm. 4.1, Appx. D.4, E.2 | `linearLibraryVF`, `libraryFlowClass`, `trajectoryGraph`, `libraryGraphMap`, Lemmas E.3–E.6 (`forall_hasDerivAt_linearLibraryVF_iff_isMinOn_sindyL2Loss`, `sindyIntegralResidual_eq_zero_iff_mulVec_eq`, `unique_libraryVF_iff_not_solvesAlgebraicEq`, `eqOn_Ici_of_occupationMeasure_eq`), `strictlyLearnableStatAllHorizons_libraryVF`, Cor. E.7 (`strictlyLearnableStatAllHorizons_sublibrary`), `empiricalGramMatrix` |
| [`UniversalApproximators.lean`](Papers/arxiv_2402_18377/UniversalApproximators.lean) | Sec. 4.2 Thm. 4.2, Appx. E.3 | `not_isTopologicallyTransitiveFlowOn_of_multistable`, `exists_ball_subset_compl_attractor`, `existsUnique_globalSolution_of_compactPerturb`, `not_isStrictlyLearnableStat_contDiffOne`, `not_isStrictlyLearnableTop_contDiffOne` |
| [`WhyOODGFails.lean`](Papers/arxiv_2402_18377/WhyOODGFails.lean) | Sec. 3.1, 4.3, Appx. C.1–C.2, D.1–D.3, D.5, D.7 | `empiricalRisk`, `dsrEmpiricalRisk`, `expectedTestRisk`, `oodgGap`, `sgdLearnabilityDistribution`, `sgdLearnabilityDistribution_eq_weighted`, `minimaVolumeLogEstimate_le_minimaBallVolumeLog`, `duffingVF_benchmark_eq_zero_iff`, `lorenzLikeVF_benchmark_eq_zero_iff`, `polyCycleVF_periodic_solution`, `exists_trigPolyCycle_unitCircle_solution`, `wassersteinOne_eq_intervalIntegral_quantile_sub`, `reservoirReadout_ls_optimal` |
| [`ErrataHelpers.lean`](Papers/arxiv_2402_18377/ErrataHelpers.lean) | Counterexample ODE & flow helpers | `oneDimFlow`, `oneDimFlow_stable_eq_props`, `twoDimFlow`, `planarRotationCLM`, `planarRotationFlow`, `singularValuesAt_planarRotationFlow` |
| [`ErrataTopological.lean`](Papers/arxiv_2402_18377/ErrataTopological.lean) | Errata 1, 2, and 5 | `lyapunovExponent_planarRotationFlow_eq_zero`, `topologicalError_planarRotationFlow_closedBall_eq_one`, `bistable_multistable_topologicalError_counterexample`, `disconnected_multistable_id_flow_basin_diff_empty` |
| [`ErrataStrongPrior.lean`](Papers/arxiv_2402_18377/ErrataStrongPrior.lean) | Erratum 3 (Sec. 3.2 & Thm. 4.1) | `cubicCutoffLibrary`, `cubicGTFlow`, `cubicAltFlow`, `cubic_library_not_strictlyLearnableTop` |
| [`ErrataSublibrary.lean`](Papers/arxiv_2402_18377/ErrataSublibrary.lean) | Erratum 4 (Appx. E.2 Cor. E.7) | `circleHopfLibrary`, `prunedRotationLibrary`, `hopfFlow`, `rotFlow`, `sublibrary_misspecification_counterexample` (trajectory & occupation-measure match on $S^1$, uniqueness of `rotFlow` along $(1,0)$, positive off-circle error on $M_{\mathrm{test}}$) |
| [`Main.lean`](Papers/arxiv_2402_18377/Main.lean) | Joint witness on $\dot{x} = x - x^3$ | `doubleWellFlow`, `isMultistableDecomposition_doubleWellFlow`, `doubleWell_missingAttractor_errors`, `strictlyLearnable_doubleWellLibrary`, `not_strictlyLearnable_contDiffOne_doubleWellFlow`, `doubleWell_theorems_instantiated` |

## Joint Instantiation

[`Main.lean`](Papers/arxiv_2402_18377/Main.lean) constructs the smooth compactly-supported double-well flow $\dot{x} =
x - x^3$ on $M = [-2, 2]$ with attractors $A_0 = \{-e_0\}$, $A_1 = \{e_0\}$ and basins
$B_0 = [-2, 0)$, $B_1 = (0, 2]$, verifying `IsMultistableDecomposition` and jointly instantiating
Theorems 3.3, 4.1, and 4.2 in `Papers.arxiv_2402_18377.doubleWell_theorems_instantiated`.

## Formalization Notes

All formalization notes below pertain to `main.tex`
(`arXiv:2402.18377v2`). Each discrepancy is witnessed by a compiling counterexample theorem in
`Papers.arxiv_2402_18377` proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and each positive theorem in `Sensitivity.lean`, `StrongPrior.lean`, and
`UniversalApproximators.lean` incorporates the sharp hypotheses needed for validity.

1. **Zero maximal Lyapunov exponent in topological error (Section 3.2, `main.tex:182-189`, Eq. (10))**:
   - *Source text*: Defines the topological agreement indicator $\mathbbm{1}_{\Phi_R}(\bm{x})$ using the strict relative-error condition $|\lambda_n - \lambda_n^R| / |\lambda_n| < \varepsilon_{\lambda_n}$.
   - *Discrepancy*: On periodic orbits, limit cycles, and neutral centers (such as the harmonic-oscillator and planar-cycle examples discussed in Fig. 1 and Appendix D.3, `main.tex:731`), the maximal Lyapunov exponent is $\lambda_n = 0$. Consequently $|\lambda_n - \lambda_n^R| / |\lambda_n|$ is undefined, and in the cleared-denominator form $|\lambda_n - \lambda_n^R| < \varepsilon_{\lambda_n} |\lambda_n|$ even $\Phi_R = \Phi$ yields $0 < 0$ (false), giving $\mathcal{E}_{\mathrm{top}}^U(\Phi) = 1$.
   - *Counterexample (`ErrataTopological.lean`)*: `Papers.arxiv_2402_18377.lyapunovExponent_planarRotationFlow_eq_zero`, `Papers.arxiv_2402_18377.topologicalError_planarRotationFlow_self_eq_one`, and `Papers.arxiv_2402_18377.topologicalError_planarRotationFlow_closedBall_eq_one` show that the unit-speed planar rotation flow on the compact forward-invariant unit disk satisfies $\lambda_i = 0$ identically and $\mathcal{E}_{\mathrm{top}}^U(\varphi) = 1$ for all $\varepsilon_\lambda, \varepsilon_{d_H}$.
   - *Resolution*: Diagonal agreement `Papers.arxiv_2402_18377.topologicalAgreeIndicator_self_eq_one` assumes $\lambda_n \neq 0$ alongside $0 < \varepsilon_\lambda, \varepsilon_{d_H}$.

2. **Topological error ball-exclusion and equality in multistable sensitivity (Section 3.2 & Appendix E.1, `main.tex:193-199, 912-931, 948-956`, Theorem 3.3 / Eqs. (57)–(59))**:
   - *Source text*: For $S = \{\bm{y} \in A_j \mid d_H(\{\bm{y}\}, A_k) \le \varepsilon_{d_H}\}$, Eqs. (57)–(58) state that $d_H(\omega(\bm{x}, \Phi_R), \omega(\bm{x}, \Phi)) \le \varepsilon_{d_H}$ for all $\bm{x} \in \bigcup_{\bm{y} \in S} D^n_{\varepsilon_{d_H}}(\bm{y})$ and $> \varepsilon_{d_H}$ on $B(A_k) \setminus \bigcup_{\bm{y} \in S} D^n_{\varepsilon_{d_H}}(\bm{y})$, concluding $\mathcal{E}_{\mathrm{top}}^M(\Phi_R) = (\mathrm{vol}(B(A_k)) - \mathrm{vol}(\bigcup_{\bm{y} \in S} D^n_{\varepsilon_{d_H}}(\bm{y}))) / \mathrm{vol}(M)$ (Eq. (59)). Additionally, Appendix E.1 (`main.tex:899`) assumes the transit time $T'$ into a target basin neighborhood satisfies $T' \le T$ at every $\bm{x} \in B(A_k)$.
   - *Discrepancy*: The limit-set distance $d_H(\omega(\bm{x}, \Phi_R), \omega(\bm{x}, \Phi))$ depends on the attractors rather than the initial state $\bm{x}$'s proximity to $S$. When $S \neq \emptyset$ with $d_H(A_j, A_k) < \varepsilon_{d_H}$, one can have $\mathcal{E}_{\mathrm{top}}^M(\Phi_R) = 0$ even though $B(A_k) \not\subseteq \bigcup_{\bm{y} \in S} D^n_{\varepsilon_{d_H}}(\bm{y})$; conversely, if the reconstruction fails on other basins as well, $\mathcal{E}_{\mathrm{top}}^M(\Phi_R)$ can strictly exceed $\mathrm{vol}(B(A_k))/\mathrm{vol}(M)$.
   - *Counterexample (`ErrataTopological.lean`)*: `Papers.arxiv_2402_18377.bistable_multistable_topologicalError_counterexample` establishes on the bistable flow $\dot{x} = x - 100x^3$ on $M = [-2, 2]$ (attractors $\{-1/10\}, \{1/10\}$) that a monostable sink at $1/10$ with $\varepsilon_{d_H} = 2/5$ has $S = \{1/10\} \neq \emptyset$ and $\mathcal{E}_{\mathrm{top}}^M = 0$ even at $x = -2 \in B_0$ (distance $21/10 > 2/5$ from $A_1$), while a sink at $1/2$ with $\varepsilon_{d_H} = 1/10$ yields $\mathrm{vol}(B_0)/\mathrm{vol}(M) < \mathcal{E}_{\mathrm{top}}^M = 1$.
   - *Resolution*: `Sensitivity.lean` proves statistical sensitivity via global support propagation over $[0, T]$ (`forwardInvariant_fst_of_statisticalError_zero`) and establishes topological sensitivity via pairwise attractor separation `epsDist ≤ dist a b` (`topologicalError_missingAttractor_case1_le_of_sep`, `topologicalError_spuriousAttractor_case2_le_of_sep`).

3. **Non-extension of Theorem 4.1 to topological error (Section 3.2 & Section 4.1, `main.tex:191, 248-252`, Theorem 4.1)**:
   - *Source text*: Line 191 specifies that statements using $\mathcal{E}_{\mathrm{gen}}$ must hold for both $\mathcal{E}_{\mathrm{top}}$ and $\mathcal{E}_{\mathrm{stat}}$, and Theorem 4.1 asserts strict learnability of $(\mathcal{B}_L, \mathcal{D})$ via Eq. (12).
   - *Discrepancy*: Uniqueness of parameters in $\mathcal{B}_L$ requires equality of trajectories via Lemma E.6, which follows from $\mathcal{E}_{\mathrm{stat}}^{M_{\mathrm{train}}}(\Phi_R) = 0$ across horizons $T > 0$ (`main.tex:1148`), not from $\mathcal{E}_{\mathrm{top}}^{M_{\mathrm{train}}}(\Phi_R) = 0$. Two distinct $C^1$ library flows can share the exact training attractor and Lyapunov spectrum while having distinct attractors on $M_{\mathrm{test}}$.
   - *Counterexample (`ErrataStrongPrior.lean`)*: `Papers.arxiv_2402_18377.cubic_library_not_strictlyLearnableTop` verifies that in the cubic library `cubicCutoffLibrary` on $M = [-3, 3]$, `cubicGTFlow` ($\dot{x} = x - x^3$) and `cubicAltFlow` ($\dot{x} = \frac{2}{3}(2x + x^2 - x^3)$) agree in attractor $\{-1\}$ and Lyapunov exponent $-2$ on $M_{\mathrm{train}} = [-3, 0)$ (where `cubicGTFlow` solves no algebraic equation in the library), giving $\mathcal{E}_{\mathrm{top}}^{M_{\mathrm{train}}} = 0$, while on $M_{\mathrm{test}} = (0, 3]$ their attractors are $\{1\}$ and $\{2\}$, yielding $\mathcal{E}_{\mathrm{top}}^{M_{\mathrm{test}}} = 1$ and `¬ IsStrictlyLearnableTop`.
   - *Resolution*: `StrongPrior.lean` proves `strictlyLearnableStatAllHorizons_libraryVF` for statistical error $\mathcal{E}_{\mathrm{stat}}$ across all horizons $T > 0$ (`IsStrictlyLearnableStatAllHorizons`, matching `main.tex:1148`).

4. **Missing $f_{GT} \in \mathcal{B}_L'$ hypothesis in Corollary E.7 (Appendix E.2, `main.tex:1155-1169`, Corollary )**:
   - *Source text*: Corollary E.7 states that when an observed trajectory $\Gamma_{\bm{x}_0} \subset \mathcal{D}$ solves an algebraic equation in $\mathcal{B}_L$, restricting $\mathcal{B}_L$ to $\mathcal{B}_L' \subset \mathcal{B}_L$ by dropping basis functions makes $(\mathcal{B}_L', \mathcal{D})$ strictly learnable.
   - *Discrepancy*: If a basis term vanishing along $\Gamma_{\bm{x}_0}$ has a nonzero coefficient in the ground-truth vector field $f_{GT}$ (so $f_{GT} \notin \mathcal{B}_L'$), then pruning it yields exact agreement along $\Gamma_{\bm{x}_0}$ yet fails to reconstruct $f_{GT}$ off $\Gamma_{\bm{x}_0}$.
   - *Counterexample (`ErrataSublibrary.lean`)*: `Papers.arxiv_2402_18377.sublibrary_misspecification_counterexample` exhibits `circleHopfLibrary` and pruned sublibrary `prunedRotationLibrary` in $\mathbb{R}^2$, where `hopfFlow ∉ libraryFlowClass prunedRotationLibrary`, `hopfFlow` solves the algebraic constraints of `circleHopfLibrary` on $S^1$ (which as a 1D curve has 2D Lebesgue measure zero), `hopfFlow` and `rotFlow` share identical trajectories and occupation measures at every $p \in S^1$ for all $t \in \mathbb{R}$ and $T > 0$ ($\mathrm{SW}_1(\mu_{p,T}^{\mathrm{hopf}}, \mu_{p,T}^{\mathrm{rot}}) = 0$), and `rotFlow` is the unique flow in `libraryFlowClass prunedRotationLibrary` matching `hopfFlow` at $(1, 0)$ across all $T > 0$, yet off $S^1$ every such pruned-library flow satisfies $\mathcal{E}_{\mathrm{stat}}^{M_{\mathrm{test}}}(\varphi_R) > 0$ on the positive-measure test disk $M_{\mathrm{test}} = \overline{B}((2, 0), 1/8)$.
   - *Resolution*: `StrongPrior.lean` proves `strictlyLearnableStatAllHorizons_sublibrary` under the explicit support assumption `hsupp : ∀ i, i ∉ S → ∀ j, θ_GT i j = 0` ($f_{GT} \in \mathcal{B}_L'$).

5. **Disconnected basins in the proof of Theorem 4.2 (Section 4.2 & Appendix E.3, `main.tex:269-274, 1176`)**:
   - *Source text*: In Appendix E.3 (`main.tex:1176`), the proof asserts that setting $V' = B(A_2) \setminus A_2$, non-transitivity of $f$ on $B(A_2)$ guarantees a nonempty open subset $V \subseteq V'$.
   - *Discrepancy*: Without connectedness (or an explicit open ball in $B(A_i) \setminus A_i$), a basin $B(A_2)$ can equal its attractor $A_2$ while remaining multistable and non-topologically-transitive.
   - *Counterexample (`ErrataTopological.lean`)*: `Papers.arxiv_2402_18377.disconnected_multistable_id_flow_basin_diff_empty` exhibits `Flow.id` on compact $M = [-2, -1] \cup [1, 2]$ with $A_0 = B_0 = [-2, -1]$ and $A_1 = B_1 = [1, 2]$, satisfying `IsMultistableDecomposition` and failing topological transitivity on both $M$ and $B_1$, yet $B_1 \setminus A_1 = \emptyset$.
   - *Resolution*: `UniversalApproximators.lean` proves `exists_ball_subset_compl_attractor` from `IsOpen M` and `IsConnected M` (and isolates the explicit ball hypothesis `ball xstar (2 * r) ⊆ B idx \ A idx` in `not_isStrictlyLearnableStat_contDiffOne` and `not_isStrictlyLearnableTop_contDiffOne_of_smallDist`).
