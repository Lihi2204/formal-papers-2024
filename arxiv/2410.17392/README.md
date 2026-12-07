# Experimental Designs for Optimizing Last-Mile Delivery (`arXiv:2410.17392v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nicholas Rios and Jie Xu**, *Experimental Designs for Optimizing Last-Mile
Delivery* (`arXiv:2410.17392v1`, 2024).

All definitions, constructions, algorithms, lemmas, corollaries, and theorems in the paper—together
with the external Rosenkrantz–Stearns–Lewis (1974) nearest-neighbor Traveling Salesperson Problem
approximation theorem cited in the proof of Theorem 4—are formalized and verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 4 simulation benchmarks and
boxplots (`Figure 1` and `Figure 2`, comparing empirical route-cost distributions across R packages
`TSP` and `glmnet` for $m = 20$) are empirical evaluation plots; all mathematical definitions and
structural claims in Section 4 (relative $D$-efficiency in Section 4.1, frequentist ridge regression
Eq. (6), vertex-degree identity $\sum_{e \ni v} x_e(\mathbf{a}) = 2$, and rank deficiency of the
unregularized design matrix $X_D$ in Section 4.2) are formalized. Four local repairable
discrepancies in the source paper are documented with formal counterexamples and adjusted formulations in
`## Formalization Notes`.

## Formalization Notes

Source paper: Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*,
`arXiv:2410.17392v1` (2024).

All definitions, algorithms, lemmas, corollaries, and theorems of `arXiv:2410.17392v1` are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Four local repairable discrepancies in the source text and appendix proofs are documented below
together with their formal counterexamples and repairs in `namespace Papers.arxiv_2410_17392`.

1. **Lemma 5 (Section 6.1, `main.tex:404-411`, `arXiv:2410.17392v1`) — Vertex
   Relabeling vs. Position Permutation**:
   - *Numbering note*: Because `main.tex` declares `\newtheorem{lemma}[theorem]{Lemma}` sharing the
     `theorem` counter with Corollary 1 and Theorems 2–4, this appendix lemma compiles as **Lemma 5**
     (even though the prose at `main.tex:429` refers to it as "Lemma 1").
   - *Source statement and proof*: The display formula in the statement of Lemma 5 (`main.tex:406`)
     writes $\pi \mathbf{a} = (1, a_{\pi_2}, a_{\pi_3}, \dots, a_{\pi_m}, 1)$, which literally
     denotes right composition $\mathbf{a} \circ \pi$ (permuting tour positions $2, \dots, m$).
     However, the proof of Lemma 5 (`main.tex:410`) explicitly uses left composition
     $\pi \circ \mathbf{a}$ (relabeling vertex names via $\pi$): *"If $i$ and $j$ are adjacent in
     $\mathbf{a}$, then by definition, $\pi_{\mathbf{a}_i}$ must be adjacent to $\pi_{\mathbf{a}_j}$.
     Hence, it follows that $x_{ij}(\mathbf{a}) = x_{\pi_i, \pi_j}(\pi \mathbf{a})$ for any pair
     $ij$."*
   - *Formal counterexample to literal position permutation*: Under right composition
     $\mathbf{a} \circ \pi$, two depot-rooted tours $\mathbf{a}_1 = (0, 1, 2, 3)$ and
     $\mathbf{a}_2 = (0, 3, 2, 1)$ on `Fin 4` traverse the same undirected edges
     ($\mathbf{x}(\mathbf{a}_1) = \mathbf{x}(\mathbf{a}_2)$ since $\mathbf{a}_2$ is the reversal of
     $\mathbf{a}_1$), whereas right composition with the position transposition $\pi = (1\ 2)$
     yields $\mathbf{a}_1 \circ \pi = (0, 2, 1, 3)$ (missing edge $\{0, 1\}$) and
     $\mathbf{a}_2 \circ \pi = (0, 2, 3, 1)$ (containing edge $\{0, 1\}$). Thus no
     tour-independent matrix $R_\pi$ satisfies
     $\mathbf{x}(\mathbf{a} \circ \pi)^{\mathsf{T}} = \mathbf{x}(\mathbf{a})^{\mathsf{T}} R_\pi$
     for all depot-rooted tours
     (`Papers.arxiv_2410_17392.not_exists_tour_independent_matrix_posPerm_fin4`).
   - *Formal repair and downstream proofs*: Under the vertex-relabeling action
     `permActTour π a = π ∘ a` used in the paper's proof (`main.tex:410`), the induced edge
     permutation matrix `edgePermMatrix π` satisfies
     $\mathbf{x}(\pi \circ \mathbf{a})^{\mathsf{T}} = \mathbf{x}(\mathbf{a})^{\mathsf{T}} R_\pi$
     for every tour $\mathbf{a}$ and vertex permutation $\pi$
     (`Papers.arxiv_2410_17392.lemma_permmatrix`), yielding Corollary 1
     (`Papers.arxiv_2410_17392.cor_fulloptimal`,
     `Papers.arxiv_2410_17392.cor_fulloptimal_discreteDesign`) and Theorem 2
     (`Papers.arxiv_2410_17392.thm_fullmomentmat`,
     `Papers.arxiv_2410_17392.thm_fullmomentmat_distinctCircuits`).

2. **Corollary 1 / Bayesian $D$-Optimality (`main.tex:117, 137, 317`, `arXiv:2410.17392v1`) —
   Isotropic vs. Anisotropic Diagonal Prior Precision $R$**:
   - *Source text*: Section 3 (`main.tex:117`) allows an arbitrary diagonal prior precision matrix
     $R = \mathrm{diag}(\sigma_{12}^{-2}, \dots, \sigma_{m-1,m}^{-2})$ with edge-dependent
     variances, and Section 3.1 (`main.tex:137`) states that Corollary 1 applies to Bayesian
     $D$-optimality $\phi(M) = |M + R|$ because *"the criterion is also symmetric and permutation
     invariant"* (which is then specialized to isotropic $R = \tau^2 I$ in Section 4.1–4.2,
     `main.tex:319, 349`).
   - *Formal counterexample for anisotropic diagonal $R$*: When $R$ has unequal diagonal entries,
     $M \mapsto |M + R|$ is not invariant under edge-permutation conjugation, and $D_f$ need not
     maximize $|M(D) + R|$. On `Fin 4` with `anisotropicPriorFin4` assigning precision `1` to edge
     `(0, 1)` and `100` to the other five edges, the single-circuit design containing `(0, 1)`
     attains strictly larger determinant $|M(D) + R| = 20{,}300{,}000{,}000$ than the full design
     $|M_f + R| = 462{,}688{,}160{,}000 / 27 \approx 1.714 \times 10^{10}$
     (`Papers.arxiv_2410_17392.not_fulloptimal_bayesD_anisotropic_fin4`).
   - *Formal repair*: For every isotropic positive prior precision $R = c I$ ($c > 0$, matching
     Section 4.1–4.2), $M \mapsto \log |M + c I|$ is strictly concave and edge-permutation
     invariant on positive semidefinite matrices, so $D_f$ is uniquely Bayesian $D$-optimal
     (`Papers.arxiv_2410_17392.cor_fulloptimal_bayesD`,
     `Papers.arxiv_2410_17392.cor_fulloptimal_bayesD_discreteDesign`,
     `Papers.arxiv_2410_17392.eq_fullDesignMomentMatrix_of_bayesD_optimal`), relative
     $D$-efficiency lies in $[0, 1]$ (`Papers.arxiv_2410_17392.relativeDEfficiency_mem_Icc`),
     and Algorithm 1 preserves Bayesian $D$-optimality
     (`Papers.arxiv_2410_17392.thm_recursivedesign_of_bayesD_optimal`).

3. **Theorem 3 (Section 3.1 & Section 6.1, `main.tex:171-176, 478`, `arXiv:2410.17392v1`) —
   Concavity vs. Strict Concavity / Moment-Matrix Equality**:
   - *Source statement and proof*: Section 3.1 (`main.tex:171`) states that Theorem 3 applies to
     any optimality criterion $\phi$ that is concave and permutation invariant, and the induction
     step in the proof (`main.tex:478`) deduces from $\phi$-optimality of $D_{m-1}$ that its
     moment matrix equals $M_f$ (via Theorem 2). However, mere concavity of $\phi$ (for example, a
     constant criterion $\phi$) is insufficient to force $M(D_{m-1}) = M_f$.
   - *Formal repair*: In `RecursiveDesign.lean`, we prove both the direct moment-matrix lifting
     form assuming `designMomentMatrix D = fullMomentFormula k`
     (`Papers.arxiv_2410_17392.thm_recursivedesign` and
     `Papers.arxiv_2410_17392.thm_recursivedesign_phi_optimal`, which yields $\phi$-optimality on
     $k + 1$ components for any concave edge-permutation-invariant $\phi$) and the repaired
     $\phi$-optimality preservation form assuming `StrictConcaveOn`
     (`Papers.arxiv_2410_17392.thm_recursivedesign_of_strictConcave_optimal`, via the uniqueness
     lemma `Papers.arxiv_2410_17392.eq_fullDesignMomentMatrix_of_strictConcave_optimal`), together
     with the isotropic Bayesian $D$-optimality specializations
     (`Papers.arxiv_2410_17392.thm_recursivedesign_of_bayesD_optimal`,
     `Papers.arxiv_2410_17392.thm_recursivedesign_bayesDOptimality_optimal`).

4. **Algorithm 4 & Theorem 4 (Section 3.3 & Section 6.1, `main.tex:272-304, 517-546`,
   `arXiv:2410.17392v1`) — Three Local Discrepancies**:
   - *(a) Rank deficiency of unconstrained Hamiltonian circuit designs vs. Assumption (a)
     (`main.tex:297, 349`)*: Under the unconstrained $\binom{m}{2}$-column edge model
     (`main.tex:110`), every Hamiltonian circuit satisfies $\sum_{e \ni v} x_e(\mathbf{a}) = 2$,
     so for $m \ge 3$ every design of Hamiltonian circuits has singular Gram matrix
     (`Papers.arxiv_2410_17392.det_designGramMatrix_eq_zero`) and no sequence of Hamiltonian
     circuit designs can have normalized moment matrices converging to a positive-definite limit
     $Q \succ 0$ (`Papers.arxiv_2410_17392.not_posDef_limit_of_hamiltonianDesign`). Moreover,
     constraining all depot-incident edge weights to $0$ (`main.tex:290, 533`) together with the
     full metric triangle inequality on all triples of $\{1, \dots, m\}$ (`main.tex:298`) forces
     $\boldsymbol{\beta}^* = \mathbf{0}$
     (`Papers.arxiv_2410_17392.eq_zero_of_depot_zero_and_triangle`). Keeping the algebraic
     design sequence general (`D k : Fin (n k) → (Fin m → Fin m)`), Assumption (a) and all
     hypotheses of Theorem 4 are jointly inhabited (e.g., via single-edge closed walks,
     `Papers.arxiv_2410_17392.exists_thm_minproblimit_prob_full_witness_fin4`).
   - *(b) Random Step 2 vertex in literal Algorithm 4 vs. the Rosenkrantz–Stearns–Lewis factor
     $C = \frac{1}{2}\lceil \log_2 m \rceil + \frac{1}{2}$ (`main.tex:275, 303, 533`)*: Step 2 of
     Algorithm 4 selects an arbitrary vertex $v_1 \in \{1, \dots, m - 1\}$ after the depot rather
     than the nearest neighbor of the depot. Under a metric satisfying Assumption (b) on `Fin 7`
     (`literalAlg4CounterexampleBeta`), the identity tour `(0, 1, 2, 3, 4, 5, 6)` is a valid
     literal Algorithm 4 output of true cost `34`, whereas `(0, 4, 2, 1, 6, 3, 5)` has cost `16`,
     exceeding $C \cdot 16 = 2 \cdot 16 = 32$
     (`Papers.arxiv_2410_17392.exists_literalAlg4_exceeds_rslApproxFactor_fin7`).
     We prove both adjusted formulations: (i) when Step 2 also uses greedy nearest-neighbor selection
     (`IsAlg4Output`), the exact Rosenkrantz–Stearns–Lewis factor
     $C = \frac{1}{2}\lceil \log_2 m \rceil + \frac{1}{2}$ holds
     (`Papers.arxiv_2410_17392.trueRouteCost_le_rslApproxFactor_mul`,
     `Papers.arxiv_2410_17392.thm_minproblimit_eps_prob`,
     `Papers.arxiv_2410_17392.thm_minproblimit_prob`); and (ii) for literal Algorithm 4 with
     arbitrary Step 2 (`IsLiteralAlg4Output`), the factor
     $C' = \frac{1}{2}\lceil \log_2(m - 1) \rceil + 1$ holds for every $m \ge 3$
     (`Papers.arxiv_2410_17392.trueRouteCost_le_literalAlg4ApproxFactor_mul`,
     `Papers.arxiv_2410_17392.thm_minproblimit_literalAlg4_eps_prob`).
   - *(c) Boundary equality $\tau(\hat{\mathbf{a}}) = C \tau(\mathbf{a}^*)$ under Bayesian prior
     shrinkage (`main.tex:535`)*: The proof at `main.tex:535` asserts that
     $\hat{y}(\hat{\mathbf{a}}) \to_p C \tau(\mathbf{a}^*)$ implies
     $\mathbb{P}(\hat{y}(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*)) \to 1$. When
     $\boldsymbol{\beta}^* = \mathbf{0}$, prior precision $R = I$, prior mean $\boldsymbol{\mu} = \mathbf{1}$,
     and $\boldsymbol{\epsilon} = \mathbf{0}$ under `repeatedSingleEdgeDesign m k`, the exact
     Bayesian posterior estimator `bayesEstimator` converges to $\mathbf{0}$ strictly from above,
     so $\hat{y}_k(\hat{\mathbf{a}}) > 0 = C \tau(\mathbf{a}^*)$ and
     $\mathbb{P}(\hat{y}_k(\hat{\mathbf{a}}) \le C \tau(\mathbf{a}^*)) = 0$ for every $k$
     (`Papers.arxiv_2410_17392.boundary_shrinkage_predictedRouteCost_gt`,
     `Papers.arxiv_2410_17392.exists_boundary_shrinkage_bayesEstimator_prob_zero`).
     We prove all three amended forms of Theorem 4: the unshifted true-cost bound
     (`Papers.arxiv_2410_17392.thm_minproblimit_eventually_trueRouteCost`,
     `Papers.arxiv_2410_17392.thm_minproblimit_eps_prob`), the predicted-cost bound with any
     tolerance $\varepsilon > 0$
     (`Papers.arxiv_2410_17392.thm_minproblimit_eventually_predictedRouteCost_add_eps`,
     `Papers.arxiv_2410_17392.thm_minproblimit_eps_prob`), and the unshifted predicted-cost
     bound under the strict-slack condition $\tau(\mathbf{a}_{\mathrm{NN}}) < C \tau(\mathbf{a}^*)$
     of `main.tex:537` (`Papers.arxiv_2410_17392.thm_minproblimit_eventually_of_strict_slack`,
     `Papers.arxiv_2410_17392.thm_minproblimit_prob`).

*Minor transcription note (Algorithm 3)*: In `HeuristicSearch.lean`, `saAcceptProb` faithfully
transcribes the minimization-signed acceptance formula
$\exp(-(\phi(M^{(t+1)}) - \phi(M^{(t)})) / (1 / \log(t + 1)))$ printed in Step 5 of Algorithm 3
(`main.tex:251`), while `le_saRun_snd` remains valid via best-so-far tracking.

## Source & Attribution

- **Title**: *Experimental Designs for Optimizing Last-Mile Delivery*
- **Author(s)**: Nicholas Rios, Jie Xu
- **Copyright**: Copyright © 2024 Nicholas Rios, Jie Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17392 (`arXiv:2410.17392v1`); arXiv stat.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_17392/Defs.lean` | Undirected edges `EdgePair m` of $K_m$, overlap matrix `edgeOverlapMatrix m` ($Q$), closed-form full-design moment matrix `fullMomentFormula m`, Hamiltonian tour edge-indicator coding `edgeIndicator` (`codeVec`), vertex-degree identity `sum_inc_edgeIndicator_eq_two` ($\sum_{e \ni v} x_e(\mathbf{a}) = 2$), tour reversal and cyclic-shift invariance, true route cost `trueRouteCost` and Eq. (1) `IsOptimalCircuit`, linear model Eq. (2) `observedCostVec`, Bayesian posterior estimator Eq. (3) `bayesEstimator`, Bayesian $D$-optimality Eq. (4) `bayesDOptimality`, and relative $D$-efficiency Eq. (5) `relativeDEfficiency`. |
| `Papers/arxiv_2410_17392/FullDesignOptimality.lean` | Section 4.2 frequentist ridge estimator Eq. (6) `ridgeEstimator` and rank deficiency of unregularized designs `det_designGramMatrix_eq_zero`; Section 6.1 Lemma 5 `lemma_permmatrix` and right-composition position-indexing counterexample `not_exists_tour_independent_matrix_posPerm_fin4`; Section 3.1 Corollary 1 `cor_fulloptimal` and Theorem 2 `thm_fullmomentmat`. |
| `Papers/arxiv_2410_17392/BayesianDOptimality.lean` | Canonical $\frac{(m-1)!}{2}$ distinct circuits `distinctCircuitsFinset` (`card_distinctCircuitsFinset`, `thm_fullmomentmat_distinctCircuits`), arbitrary discrete design-measure Corollary 1 (`cor_fulloptimal_discreteDesign`), isotropic Bayesian $D$-optimality (`cor_fulloptimal_bayesD`, `cor_fulloptimal_bayesD_discreteDesign`, `bayesDOptimality_eq_pow_mul_momentBayesDCriterion`, `cor_fulloptimal_bayesDOptimality`), relative $D$-efficiency bounds in $[0, 1]$ (`relativeDEfficiency_mem_Icc`), strict-concavity moment-matrix uniqueness (`eq_fullDesignMomentMatrix_of_strictConcave_optimal`, `eq_fullDesignMomentMatrix_of_bayesD_optimal`), and anisotropic diagonal-$R$ counterexample `not_fulloptimal_bayesD_anisotropic_fin4`. |
| `Papers/arxiv_2410_17392/RecursiveDesign.lean` | Section 3.1 Algorithm 1 recursive fractional design construction (`alg1Row`, `alg1Design`), Theorem 3 (`thm_recursivedesign`, `thm_recursivedesign_phi_optimal`, `thm_recursivedesign_of_strictConcave_optimal`, `thm_recursivedesign_of_bayesD_optimal`, `thm_recursivedesign_bayesDOptimality_optimal`), and Table 1 optimal half-fractional design in $m = 5$ components (`table1DesignM5`, `table1DesignM5_momentMatrix`, `table1DesignM5_phi_optimal`, `table1DesignM5_bayesD_optimal`, `table1DesignM5_bayesDOptimality_optimal`). |
| `Papers/arxiv_2410_17392/HeuristicSearch.lean` | Section 3.2 Algorithm 2 Bubble Sorting (`swapRowPositions`, `bubbleExchangeStep`, `bubbleSortPass`, `bubbleSortDesign`) and Algorithm 3 Simulated Annealing (`saAcceptProb`, `saStep`, `saRun`, faithfully transcribing the minimization-signed acceptance formula of `main.tex:251`) with monotonicity and Hamiltonian-tour preservation proofs. |
| `Papers/arxiv_2410_17392/OptimalOrder.lean` | Section 3.3 Algorithm 4 greedy nearest-neighbor circuit search (`IsAlg4Output`, `exists_isAlg4Output`), Bayesian posterior consistency (`tendsto_bayesEstimator_of_consistency`, `tendsto_measure_bayesEstimator_dist_gt_zero`), Theorem 4 (`thm_minproblimit_eventually_trueRouteCost`, `thm_minproblimit_eventually_predictedRouteCost_add_eps`, `thm_minproblimit_eventually_of_strict_slack`, `thm_minproblimit_eps_prob`, `thm_minproblimit_eps_prob_one`, `thm_minproblimit_prob`), boundary prior-shrinkage counterexample `boundary_shrinkage_predictedRouteCost_gt`, and `Fin 4` metric witness `exists_thm_minproblimit_joint_witness_fin4`. |
| `Papers/arxiv_2410_17392/OptimalOrderAudit.lean` | Rank-deficiency obstruction `not_posDef_limit_of_hamiltonianDesign`, depot-zero metric collapse `eq_zero_of_depot_zero_and_triangle`, literal Algorithm 4 predicate `IsLiteralAlg4Output` with `Fin 7` counterexample `exists_literalAlg4_exceeds_rslApproxFactor_fin7` (`34 > 32`), sharp literal Algorithm 4 approximation bound `trueRouteCost_le_literalAlg4ApproxFactor_mul` ($\frac{1}{2}\lceil \log_2(m - 1) \rceil + 1$) and probability limits (`thm_minproblimit_literalAlg4_eps_prob`, `thm_minproblimit_literalAlg4_eps_prob_one`), concrete `bayesEstimator` boundary counterexample `exists_boundary_shrinkage_bayesEstimator_prob_zero`, and complete joint witness `exists_thm_minproblimit_prob_full_witness_fin4`. |
| `Papers/arxiv_2410_17392.lean` | Top-level umbrella re-exporting all modules of the paper. |
| `PaperLib/Optimization/Combinatorial/NearestNeighborTsp.lean` | Reusable combinatorial formalization of cyclic tours, greedy nearest-neighbor TSP tours, sub-cycle shortcut inequalities, and Rosenkrantz, Stearns, and Lewis (1974), Theorem 1 (`Optimization.rosenkrantz_stearns_lewis_nearestNeighbor_bound`, `Optimization.rosenkrantz_stearns_lewis_nearestNeighbor_bound_ceil_logb`). |

## Source-to-Lean Fidelity Table

| Source Item | Source Location (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2410_17392`) | File | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eq. (1) Optimal Hamiltonian circuit problem | Section 2, Eq. (1) (L98–101) | `trueRouteCost`, `IsOptimalCircuit` | `Defs.lean` | Proved | Standard Lean axioms | Invariant under `tourReverse` and `tourShift`. |
| Eq. (2) Edge-indicator linear model | Section 3, Eq. (2) (L108–112) | `edgeIndicator`, `codeVec`, `designMatrix`, `observedCostVec` | `Defs.lean` | Proved | Standard Lean axioms | Includes `card_edgePair` ($\binom{m}{2}$ edges) and `sum_edgeIndicator_eq_card`. |
| Eq. (3) Bayesian posterior parameter estimator | Section 3, Eq. (3) (L118–120) | `bayesEstimator`, `bayesEstimator_zero_prior` | `Defs.lean` | Proved | Standard Lean axioms | Specializes to `ProbabilityTheory.multipleOlsEstimate` when $R = 0$. |
| Eq. (4) Bayesian $D$-optimality criterion | Section 3.1, Eq. (4) (L127–130) | `bayesDOptimality`, `momentBayesDCriterion`, `bayesDOptimality_eq_pow_mul_momentBayesDCriterion`, `designMomentMatrix_eq_infoMatrix_empiricalFin` | `Defs.lean`, `BayesianDOptimality.lean` | Proved | Standard Lean axioms | Bridged to `ProbabilityTheory.infoMatrix` on `DiscreteDesign.empiricalFin` and scaled to `momentBayesDCriterion`. |
| Corollary 1: Universal $\phi$-optimality & Bayesian $D$-optimality of $D_f$ | Section 3.1 & 6.1, Corollary 1 (L132–137, L414–436) | `cor_fulloptimal`, `cor_fulloptimal_discreteDesign`, `cor_fulloptimal_bayesD`, `cor_fulloptimal_bayesDOptimality`, `not_fulloptimal_bayesD_anisotropic_fin4` | `FullDesignOptimality.lean`, `BayesianDOptimality.lean` | Proved | Standard Lean axioms | Proved for arbitrary discrete design measures, fixed-run-size Eq. (4), and isotropic $R = c I$; includes anisotropic-$R$ counterexample (`## Formalization Notes`). |
| Theorem 2: Closed-form full-design moment matrix $M_f$ | Section 3.1 & 6.1, Theorem 2 (L139–150, L438–459) | `thm_fullmomentmat`, `card_distinctCircuitsFinset`, `thm_fullmomentmat_distinctCircuits` | `FullDesignOptimality.lean`, `BayesianDOptimality.lean` | Proved | Standard Lean axioms | Proves $\frac{2}{(m-1)!} X_f^{\mathsf{T}} X_f = \frac{2}{m-1} I + \frac{2}{(m-1)(m-2)} Q$ over the $\frac{(m-1)!}{2}$ distinct circuits for $m \ge 3$. |
| Algorithm 1: Recursively generate optimal fractional design | Section 3.1, Algorithm 1 (L155–169) | `alg1Row`, `alg1Perm`, `alg1Design`, `isHamiltonianTour_alg1Design` | `RecursiveDesign.lean` | Proved | Standard Lean axioms | Produces $B \cdot k$ depot-rooted Hamiltonian circuits on $k + 1$ vertices. |
| Theorem 3: Recursive preservation of $\phi$-optimality | Section 3.1 & 6.1, Theorem 3 (L173–176, L461–514) | `thm_recursivedesign`, `thm_recursivedesign_phi_optimal`, `thm_recursivedesign_of_strictConcave_optimal`, `thm_recursivedesign_of_bayesD_optimal`, `thm_recursivedesign_bayesDOptimality_optimal` | `RecursiveDesign.lean` | Proved | Standard Lean axioms | Derives $\phi$-optimality and Eq. (4) Bayesian $D$-optimality on $k + 1$ components from moment-matrix equality or strict-concavity / Bayesian $D$-optimality on $k \ge 3$ components (`## Formalization Notes`). |
| Table 1: Optimal half-fractional subset for $m = 5$ | Section 3.1, Table 1 (L180–194) | `table1DesignM5`, `table1DesignM5_momentMatrix`, `table1DesignM5_phi_optimal`, `table1DesignM5_bayesD_optimal`, `table1DesignM5_bayesDOptimality_optimal` | `RecursiveDesign.lean` | Proved | Standard Lean axioms | Exact verification of $M(D_5) = M_{f,5}$, universal $\phi$-optimality, and isotropic Bayesian $D$-optimality (normalized and Eq. (4)). |
| Algorithm 2: Bubble sorting design exchange algorithm | Section 3.2, Algorithm 2 (L206–231) | `bubbleExchangeStep`, `bubbleSortPass`, `bubbleSortDesign`, `le_bubbleSortDesign`, `isHamiltonianTour_bubbleSortDesign` | `HeuristicSearch.lean` | Proved | Standard Lean axioms | Monotone non-decreasing in $\phi$ and preserves Hamiltonian tours. |
| Algorithm 3: Simulated annealing design search | Section 3.2, Algorithm 3 (L238–257) | `saAcceptProb`, `saStep`, `saRun`, `le_saRun_snd`, `isHamiltonianTour_saRun_snd` | `HeuristicSearch.lean` | Proved | Standard Lean axioms | Faithfully transcribes the minimization-signed acceptance formula of `main.tex:251`; preserves Hamiltonian tours and tracks best-so-far design $D^*$. |
| Algorithm 4: Nearest-neighbor search for optimal circuit | Section 3.3, Algorithm 4 (L272–288) | `IsAlg4Output`, `exists_isAlg4Output`, `IsLiteralAlg4Output`, `exists_literalAlg4_exceeds_rslApproxFactor_fin7` | `OptimalOrder.lean`, `OptimalOrderAudit.lean` | Proved | Standard Lean axioms | Formalizes both greedy Step 2 (`IsAlg4Output`) and literal arbitrary Step 2 (`IsLiteralAlg4Output`) with `Fin 7` RSL counterexample (`## Formalization Notes`). |
| Theorem 4: Asymptotic approximation bound for Algorithm 4 | Section 3.3 & 6.1, Theorem 4 (L294–304, L517–546) | `tendsto_bayesEstimator_of_consistency`, `thm_minproblimit_eps_prob`, `thm_minproblimit_eps_prob_one`, `thm_minproblimit_prob`, `thm_minproblimit_literalAlg4_eps_prob`, `thm_minproblimit_literalAlg4_eps_prob_one`, `not_posDef_limit_of_hamiltonianDesign`, `exists_boundary_shrinkage_bayesEstimator_prob_zero`, `exists_thm_minproblimit_prob_full_witness_fin4` | `OptimalOrder.lean`, `OptimalOrderAudit.lean` | Proved | Standard Lean axioms | Proves both greedy Step 2 ($C = \frac{1}{2}\lceil \log_2 m \rceil + \frac{1}{2}$) and literal Step 2 ($C' = \frac{1}{2}\lceil \log_2(m - 1) \rceil + 1$) forms (both tail-zero and $P(\cdot \le \cdot) \to 1$), rank-deficiency & boundary counterexamples, and complete `Fin 4` joint witness (`## Formalization Notes`). |
| Section 4.1 Eq. (5) Relative $D$-efficiency | Section 4.1, Eq. (5) (L315–317) | `relativeDEfficiency`, `relativeDEfficiency_self_eq_one`, `relativeDEfficiency_mem_Icc` | `Defs.lean`, `BayesianDOptimality.lean` | Proved | Standard Lean axioms | Lies in $[0, 1]$ for isotropic $R = c I$ ($c > 0$) and equals $1$ when $M(D) = M_f$. |
| Section 4.2 Eq. (6) Frequentist ridge model & rank deficiency | Section 4.2, Eq. (6) (L347–355) | `sum_inc_edgeIndicator_eq_two`, `ridgeEstimator`, `designMatrix_mulVec_incDiffVec_eq_zero`, `det_designGramMatrix_eq_zero` | `Defs.lean`, `FullDesignOptimality.lean` | Proved | Standard Lean axioms | Proves $\sum_{e \ni v} x_e(\mathbf{a}) = 2$ and $\det(X_D^{\mathsf{T}} X_D) = 0$ for all circuit designs when $m \ge 3$. |
| Lemma 5: Edge-coding permutation matrix representation | Section 6.1, Lemma 5 (L404–411) | `lemma_permmatrix`, `elemInfoMatrix_permActTour`, `not_exists_tour_independent_matrix_posPerm_fin4` | `FullDesignOptimality.lean` | Proved | Standard Lean axioms | Compiles as Lemma 5 under `main.tex`'s shared theorem counter (referred to as "Lemma 1" at `main.tex:429`); proved for vertex relabeling $\pi \circ \mathbf{a}$ with counterexample for right composition $\mathbf{a} \circ \pi$ (`## Formalization Notes`). |
