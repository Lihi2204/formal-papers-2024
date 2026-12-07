# Synchronous Heterogeneous Exclusion Processes on Open Lattice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marina V. Yashina** and **Alexander G. Tatashev**, *Synchronous Heterogeneous Exclusion Processes on Open Lattice* (`arXiv:2411.12419v1` / `arXiv:2411.12419v1`, 2024).

## Formalization Notes

Source: Marina V. Yashina and Alexander G. Tatashev, *Synchronous Heterogeneous Exclusion Processes on Open Lattice*, `arXiv:2411.12419v1` (`arXiv:2411.12419v1`, submitted 2024-11-19), `sinch.tex`.

---

### 1. Boundary Probability Exclusions in Section 4, Theorem 1 (`sinch.tex`, lines 98–118)

- **Source statement and proof**: Section 3 (`sinch.tex`, lines 98–103) introduces the arrival probability $\alpha$, arrival-type probabilities $a_1, \dots, a_K$ ($\sum_{k=1}^K a_k = 1$), forward-hop probabilities $p_1, \dots, p_K$, and exit probabilities $\beta_1, \dots, \beta_K$ on $N$ cells without explicitly excluding the endpoints $0$ and $1$ (and Section 1, line 57 notes the deterministic boundary $p = 1$). Theorem 1 (`sinch.tex`, lines 116–118) states that for every state $(x_1, \dots, x_N)$, the $t$-step state probability converges as $t \to \infty$ to a limit independent of the initial state, arguing that all $M = (K + 1)^N$ states form a single aperiodic communicating class via $(0, \dots, 0)$ with positive self-transition probabilities at every state.
- **Boundary behavior**:
  1. At the deterministic upper boundary $\alpha = p_1 = p_2 = \beta_1 = \beta_2 = 1$ with $N = 2, K = 2$, and $a = (1/2, 1/2)$ (where all rates lie strictly in $(0, 1]$ and $p^* = \beta^* = 1$ in Equations (1)–(2)), the chain is periodic of period $2$: starting from $(0, 0)$, the $t$-step probability of state $(1, 0)$ alternates between $1/2$ (odd $t$) and $0$ (positive even $t$) and does not converge as $t \to \infty$.
  2. At $\alpha = 1/2, a = (1/2, 1/2), p = (1/2, 1/2), \beta = (1, 1)$ on $N = 2, K = 2$, every incoming one-step transition probability into state $(1, 1)$ is zero, so the $(K + 1)^N$ states do not form a single communicating class, although the chain remains ergodic with zero stationary mass on $(1, 1)$.
  3. At $\alpha = p_1 = p_2 = \beta_1 = \beta_2 = 0$, the transition matrix is the identity matrix, so the limiting distribution depends on the initial state.
- **Formal counterexamples**: `Papers.arxiv_2411_12419.all_one_twoCell_parameters`, `Papers.arxiv_2411_12419.not_isErgodicChain_all_one_twoCell`, `Papers.arxiv_2411_12419.not_isIrreducible_exit_one_twoCell`, `Papers.arxiv_2411_12419.isErgodicChain_exit_one_twoCell`, and `Papers.arxiv_2411_12419.not_isErgodicChain_zero_rates_twoCell` in `Papers/arxiv_2411_12419/Ergodicity.lean`.
- **Amended statements**:
  - In the interior regime $\alpha \in (0, 1)$, $a_k > 0$ ($\sum_k a_k = 1$), $p_k \in (0, 1)$, and $\beta_k \in (0, 1)$, all $(K + 1)^N$ states form a single aperiodic communicating class (`isIrreducible_transitionMatrix`, `isPrimitive_transitionMatrix`) and Theorem 1 holds with strictly positive stationary probabilities (`theorem1_ergodic_interior`).
  - More generally, for all $\alpha \in [0, 1)$, $a_k \ge 0$ ($\sum_k a_k = 1$), $p_k \in (0, 1]$, and $\beta_k \in (0, 1]$, ergodicity and initial-state-independent convergence hold via Doeblin drainage to $(0, \dots, 0)$ (`isErgodicChain_transitionMatrix`, `tendsto_pow_transitionMatrix_stationaryDist`).

---

### 2. Omitted Exit Factor $\beta$ in Section 6, Equation (23) (`sinch.tex`, lines 187–188)

- **Source display**: In the proof of Theorem 2 (`arXiv:2411.12419v1`, Section 6, lines 187–188), the stationary balance equation for state $(2, 0)$ is printed as
  $$p_2 P(2, 0) = \alpha a_2 P(0, 0) + \alpha a_2 \beta P(0, 1) + \alpha a_2 P(0, 2) + \beta P(2, 1) + \beta P(2, 2),$$
  omitting the factor $\beta$ on the third right-hand term $\alpha a_2 \beta P(0, 2)$ representing simultaneous arrival of a type-$2$ particle at cell $1$ and exit from cell $2$ (cf. the symmetric Equation (20) on line 184 and the substitution step in Equation (33) on line 221; minor display misprints also appear in intermediate proof lines (30), (33), (34), and (36), while Theorems 2–5 themselves hold as stated).
- **Formal counterexample**: `Papers.arxiv_2411_12419.printed_eq23_false_example` in `Papers/arxiv_2411_12419/TwoCellExact.lean` verifies on the interior parameter tuple $\alpha = 2/5$, $a = (3/7, 4/7)$, $p = (3/5, 4/5)$, $\beta = 3/10$ that the unique stationary distribution $P$ satisfies $p_2 P(2, 0) \ne \alpha a_2 P(0, 0) + \alpha a_2 \beta P(0, 1) + \alpha a_2 P(0, 2) + \beta P(2, 1) + \beta P(2, 2)$ because $\alpha a_2 (1 - \beta) P(0, 2) > 0$.
- **Formalized statement**: `Papers.arxiv_2411_12419.stationaryDist_twoCell_equations_fin2` (and `vecMul_transitionMatrix_twoCell_iff` for arbitrary $K$) proves the exact stationary balance equation with $\alpha a_2 \beta P(0, 2)$, and `theorem2_stationaryDist_twoCell`–`theorem5_flowRate_twoCell` establish Theorems 2–5 without alteration.

---

### 3. Numerical Entries in Section 7, Table 1 (Rows 4–5) and the $N = 3$ Benchmark (`sinch.tex`, lines 309–323)

- **Source displays**: Section 7 (`arXiv:2411.12419v1`, lines 291–323) tabulates four-decimal exact and harmonic-mean approximate stationary densities and flow rates for five $N = 2, K = 2$ parameter sets (Table 1) and one $N = 3, K = 2$ parameter set. While Rows 1–3 of Table 1 match the rounded exact rational values in every entry (`twoCell_approx_case1`–`twoCell_approx_case3`), three numerical discrepancies occur in the remaining displays:
  1. **Table 1, Row 4 (`sinch.tex`, line 309; $\alpha = 8/25, a = (3/4, 1/4), p = (12/25, 18/25), \beta = (9/25, 11/25)$)**: the exact second-cell density is $\rho_2 = 2550072 / 5726773 \approx 0.4453$, whereas Table 1 prints `0.4393` (all other five entries in Row 4 match to four decimal places).
  2. **Table 1, Row 5 (`sinch.tex`, line 312; printed with $\alpha = 8/25, a = (3/4, 1/4), p = (12/25, 18/25), \beta = (1/25, 11/25)$)**: for the printed parameter $\beta_1 = 1/25$, the exact values are $\rho_1 = 11034395 / 12881933 \approx 0.8566$, $\rho_2 = 11421144 / 12881933 \approx 0.8866$, $J = 14780304 / 322048325 \approx 0.0459$ and the approximate values are $\rho_1^* = 43165 / 50491 \approx 0.8549$, $\rho_2^* = 45288 / 50491 \approx 0.8970$, $J^* = 58608 / 1262275 \approx 0.0464$, differing from the printed entries `0.5744/0.5723`, `0.5958/0.6048`, `0.1362/0.1369`.
  3. **Three-cell comparison (`sinch.tex`, lines 318–323; $N = 3, K = 2, \alpha = 1/5, a = (2/5, 3/5), p = (2/5, 3/5), \beta = (1/5, 3/10)$)**: for $S$, $\rho_1 = 80743150168 / 202469223383 \approx 0.3988$, $\rho_2 = 88568050027 / 202469223383 \approx 0.4374$, and $J = 24345214643 / 202469223383 \approx 0.1202$ agree with the printed values, whereas $\rho_3 = 97380858572 / 202469223383 \approx 0.4810$ (printed `0.4764`); for $S^*$ ($p^* = 1/2, \beta^* = 1/4$), the exact stationary values are $\rho_1^* = 49/124 \approx 0.3952$, $\rho_2^* = 27/62 \approx 0.4355$, $\rho_3^* = 15/31 \approx 0.4839$, and $J^* = 15/124 \approx 0.1210$ rather than printed `0.4012, 0.4415, 0.4838, 0.1198`.
- **Formal certificates**: `Papers.arxiv_2411_12419.twoCell_approx_case4`, `Papers.arxiv_2411_12419.twoCell_approx_case5`, and `Papers.arxiv_2411_12419.threeCell_approx_benchmark` in `Papers/arxiv_2411_12419/Approximation.lean`.

## Source & Attribution

- **Title**: *Synchronous Heterogeneous Exclusion Processes on Open Lattice*
- **Author(s)**: Marina V. Yashina, Alexander G. Tatashev
- **Copyright**: Copyright © 2024 Marina V. Yashina, Alexander G. Tatashev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12419 (`arXiv:2411.12419v1` / `arXiv:2411.12419v1`, submitted 2024-11-19); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, proofs, and numerical benchmarks of `arXiv:2411.12419v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2411_12419`.

Specifically, the formalization covers:

1. **General $N$-cell, $K$-type synchronous open-lattice exclusion process $S$ and auxiliary single-type process $S^*$** (Sections 2, 3, and 5):
   - Configuration space `State N K = Fin N → Fin (K + 1)` of cardinality $(K + 1)^N$, occupancy indicator `eta`, coarse-graining projection `coarseGrain`, and state fibers `coarseGrainSet` ($G(x_1^*, \dots, x_N^*)$), together with the ten-cell, two-type Figure 1 example (`figure1_coarseGrain_example`).
   - Synchronous boundary arrival, internal forward hopping, and right-boundary exit transitions (`StepChoice`, `nextState`, `choiceWeight`), row-stochastic transition matrix `transitionMatrix`, and measure-theoretic Markov kernel `transitionKernel` (`IsMarkovKernel`).
   - Weighted harmonic-mean rates `harmonicRate` ($p^* = (\sum_k a_k / p_k)^{-1}$ and $\beta^* = (\sum_k a_k / \beta_k)^{-1}$) and the associated single-type system `auxTransitionMatrix` ($S^*$).
   - Canonical stationary distributions `stationaryDist` and `auxStationaryDist`, cell occupancy densities `cellDensity` ($\rho_i$) and `auxCellDensity` ($\rho_i^*$), flow rates `entryFlowRate` ($J$), `sectionFlowRate`, `exitFlowRate`, and `auxFlowRate` ($J^*$), and general-$N$, general-$K$ stationary current conservation (`entryFlowRate_eq_alpha_mul_one_sub_cellDensity`, `sectionFlowRate_eq_entryFlowRate`, `exitFlowRate_eq_entryFlowRate`).

2. **Ergodicity, irreducibility, primitivity, and stationary balance equations** (Section 4, Theorem 1):
   - In the interior regime $\alpha, p_k, \beta_k \in (0, 1)$ and $a_k > 0$ ($\sum_k a_k = 1$), all $(K + 1)^N$ states communicate via the empty lattice $(0, \dots, 0)$, every state has a positive self-loop probability, `transitionMatrix` is irreducible and primitive (`isIrreducible_transitionMatrix`, `isPrimitive_transitionMatrix`), the stationary distribution is strictly positive (`stationaryDist_pos`), and $t$-step transition probabilities converge to `stationaryDist` independently of the initial state (`theorem1_ergodic_interior`).
   - More generally, for all $\alpha \in [0, 1)$, $p_k \in (0, 1]$, and $\beta_k \in (0, 1]$, Doeblin contraction via drainage to $(0, \dots, 0)$ yields `isErgodicChain_transitionMatrix`, `existsUnique_stationaryDist`, `stationaryDist_offDiag_balance`, and `tendsto_pow_transitionMatrix_stationaryDist`, together with the corresponding results for $S^*$ (`isErgodicChain_auxTransitionMatrix`).
   - Boundary sharpness counterexamples at $\alpha = p_k = \beta_k = 1$, at $\beta_k = 1$, and at $\alpha = p_k = \beta_k = 0$ are proved on $N = 2, K = 2$.

3. **Exact stationary reduction for $N = 2$ with equal exit probabilities** (Section 6, Equations (3)–(26) and Theorems 2–5):
   - Explicit two-cell transition probabilities and stationary balance equations (`vecMul_transitionMatrix_twoCell_iff`), closed-form rational stationary distribution of $S^*$ (`singleTypeTwoCellDist`, `auxStationaryDist_twoCell_equations`), and linear-algebraic uniqueness for all $\alpha \in [0, 1]$, $p_k \in (0, 1]$, and $\beta \in (0, 1]$.
   - Exact product-harmonic lifting reduction from $S^*$ to $S$ when $\beta_k = \beta$, proved first for arbitrary $K$ (`existsUnique_stationary_twoCell_const_exit`, `stationaryDist_twoCell_const_exit_apply`, `sum_coarseGrainSet_twoCell_const_exit`, `cellDensity_twoCell_const_exit`, `entryFlowRate_twoCell_const_exit`, `sectionFlowRate_twoCell_const_exit`, `exitFlowRate_twoCell_const_exit`) and specialized verbatim to $K = 2$ (`theorem2_stationaryDist_twoCell`, `theorem3_sum_coarseGrainSet_twoCell`, `theorem4_cellDensity_twoCell`, `theorem5_flowRate_twoCell`), accompanied by a non-degenerate intended-domain witness (`intendedDomain_twoCell_witness`).

4. **Harmonic-mean approximation for unequal exit probabilities, Table 1, and $N = 3$ benchmark** (Section 7):
   - Exact closed-form rational stationary distribution `twoCellHetDist`, cell densities, and flow rate for the general $K$-type two-cell process with unequal exit probabilities $\beta : \mathrm{Fin}\,K \to \mathbb{R}$ (`stationaryDist_twoCell_eq_twoCellHetDist`).
   - Exact and approximate reduced rational fractions, strict exact-versus-approximate inequalities ($\rho_i \ne \rho_i^*$, $J \ne J^*$), and four-decimal comparisons for all five parameter sets in Table 1 (`twoCell_approx_case1`–`twoCell_approx_case5`).
   - General-$K$ symbolic three-cell stationary balance system (`vecMul_transitionMatrix_threeCell_iff`) and exact $27$-state and auxiliary $8$-state stationary distributions, cell densities, and flow rates for the $N = 3, K = 2$ benchmark (`threeCell_approx_benchmark`).

## Section-to-Module Mapping

| Paper Section (`sinch.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2, 3, 5 & Fig. 1 (model, $S^*$, coarse-graining, densities, flows) | `Papers/arxiv_2411_12419/Model.lean` | `State`, `eta`, `coarseGrainSet`, `figure1_coarseGrain_example`, `nextState`, `transitionMatrix`, `transitionKernel`, `harmonicRate`, `auxTransitionMatrix`, `stationaryDist`, `cellDensity`, `entryFlowRate`, `sectionFlowRate_eq_entryFlowRate`, `exitFlowRate_eq_entryFlowRate` |
| Section 4 (Theorem 1 & balance system) | `Papers/arxiv_2411_12419/Ergodicity.lean` | `exists_pow_pos_to_zero`, `exists_pow_pos_from_zero`, `isIrreducible_transitionMatrix`, `isPrimitive_transitionMatrix`, `isErgodicChain_transitionMatrix`, `tendsto_pow_transitionMatrix_stationaryDist`, `stationaryDist_offDiag_balance`, `theorem1_ergodic_interior` |
| Section 6 (Eqs. (3)–(26) & Theorems 2–5) | `Papers/arxiv_2411_12419/TwoCellExact.lean` | `singleTypeTwoCellDist`, `auxStationaryDist_twoCell_equations`, `twoCellLiftedDist`, `existsUnique_stationary_twoCell_const_exit`, `stationaryDist_twoCell_equations_fin2`, `theorem2_stationaryDist_twoCell`, `theorem3_sum_coarseGrainSet_twoCell`, `theorem4_cellDensity_twoCell`, `theorem5_flowRate_twoCell`, `intendedDomain_twoCell_witness` |
| Section 7 (Table 1 & $N = 3$ comparison) | `Papers/arxiv_2411_12419/Approximation.lean` | `twoCellHetDist`, `stationaryDist_twoCell_eq_twoCellHetDist`, `twoCell_approx_case1`–`twoCell_approx_case5`, `vecMul_transitionMatrix_threeCell_iff`, `threeCell_approx_benchmark` |
| Umbrella re-export | `Papers/arxiv_2411_12419.lean` | Re-exports `Model`, `Ergodicity`, `TwoCellExact`, and `Approximation` |
