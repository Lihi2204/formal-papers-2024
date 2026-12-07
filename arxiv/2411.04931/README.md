# Quantum Advantage with Faulty Oracle (`arXiv:2411.04931`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **David Rasmussen Lolck, Laura Mančinska, and Manaswi Paraashar**, *Quantum Advantage with Faulty Oracle* (`arXiv:2411.04931`).

## Source & Attribution

- **Title**: *Quantum Advantage with Faulty Oracle*
- **Author(s)**: David Rasmussen Lolck, Laura Mančinska, Manaswi Paraashar
- **Copyright**: Copyright © 2024 David Rasmussen Lolck, Laura Mančinska, Manaswi Paraashar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04931 (`arXiv:2411.04931v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A faulty quantum oracle $O_{f, p}$ for $f : \{0, 1\}^n \to \{0, 1\}^m$ acts on density matrices via the quantum channel $O_{f, p}(\rho) = (1 - p) O_f \rho O_f^\dagger + p \rho$, failing (applying the identity) independently with probability $p$ on each query. The paper constructs a general compiler turning any $q$-query bounded-error quantum algorithm accessing a fault-free oracle $O_f$ into a fault-tolerant quantum algorithm accessing a faulty oracle $O_{f, p}$ (for any known $0 \le p \le 1/2$) with overhead $O(q^3 m^2 \ln q)$ queries, thereby preserving super-polynomial quantum query advantage under constant oracle fault rates.

The formalization builds on `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.Quantum.{ket, prodState, pureState, IsDensityMatrix, partialTraceRight, traceDistance, unitaryEquiv, densityConj, rootFidelity, POVM}` and `Cslib.Probability.PMF.{uniformOfFintype, pi_sum_abs_sub_mean_ge}`), proving every definition, algorithm, lemma, theorem, and corollary unconditionally under standard Lean axioms (`0` `sorry`s, `0` custom axioms).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2411_04931.Prelims` | Quantum registers, rotations $R_\theta$, Pauli-$X$, ideal and faulty oracles $O_f$ / $O_{f, p}$, noise-padding reduction ($0 \le p \le 1/2 \to p = 1/2$), Definition 3.1, Observations 3.2–3.3, Lemma 3.4 |
| `Papers.arxiv_2411_04931.RandomWalk` | Action sequences (Definitions 4.1–4.2), Observation 4.3 (with counterexample & repair), Lemma 4.4 (i.i.d. step signs), Lemma 4.5 (with counterexample & parity-sign bijection/distributional repair), Lemma 4.6 (Hoeffding bound), Lemma 4.7 |
| `Papers.arxiv_2411_04931.BooleanOracle` | Boolean circuits $F_f^t$ (`alg:robust-0-oracle`) and $G_f^t$ (`alg:robust-full-oracle`), Lemmas 4.8–4.11, Theorem 4.12 |
| `Papers.arxiv_2411_04931.MultiBitOracle` | Parallel $m$-qubit tensor operators, multi-bit circuits $F_f^t$ (`alg:robust-0-oracle-multi`) and $G_f^t$ (`alg:robust-full-oracle-multi`), coordinate-wise block factorization, inductive telescoping error bound, Theorem 5.1 (with workspace extension) |
| `Papers.arxiv_2411_04931.Algorithm` | Ideal & robustified $q$-query algorithms, step-by-step faulty-oracle channel equivalences, Theorem 6.1, Corollary 6.2, Theorem 2.1 (general POVM approximation and exact $4/5 \to 4/5$ bounded-error form via 3-way plurality), and joint non-vacuity witness `main_theorems_nonvacuous` |
| `Papers.arxiv_2411_04931` | Root module re-exporting all five submodules |

## Source-to-Lean Mapping

Every compiled mathematical claim in `main.tex` (`arXiv:2411.04931`) is mapped below inside `namespace Papers.arxiv_2411_04931`:

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 2.1 (`thm: Informal Main Theorem`, L238–241) | `robustify_queryAlgorithm_approx`, `robustify_boundedError_function`, `robustQueryCount_le_asymptotic` | Proved (general POVM + $4/5 \to 4/5$ plurality) |
| Problem (`[RS08]`, L256–258) | — | Informal open problem statement (motivating context) |
| Noise padding ($0 \le p \le 1/2 \to p = 1/2$, L555–556) | `faultyOracleChannel`, `noisePadding_faultyOracleChannel` | Proved |
| Definition 3.1 (Absolute Angle Difference $\Phi$, L460–465) | `absAngleDiff`, `absAngleDiff_angleState` | Formalized |
| Observation 3.2 (`obs:replace-angle-difference`, L468–472) | `norm_sub_le_absAngleDiff`, `norm_prodState_ket_sub_le_absAngleDiff` | Proved |
| Observation 3.3 (`obs:oracle-action`, L480–487) | `faultyBoolOracleOp_action`, `pauliXOp_eq_reflection_ketPlus` | Proved |
| Lemma 3.4 (`lem:dist-to-trace-dist`, L507–547) | `traceDistance_pureState_eq`, `traceDistance_pureState_le_norm_sub` | Proved (exact $\sqrt{1 - |\langle\phi,\psi\rangle|^2}$ + bound) |
| Algorithm 1 (`alg:robust-0-oracle`, L590–603) | `robustZeroOracleUnitary`, `robustZeroOracleOp` | Formalized |
| Algorithm 2 (`alg:robust-full-oracle`, L605–619) | `robustFullOracleUnitary`, `robustFullOracleOp`, `robustFullOracleOp_eq_circuit` | Formalized & gate-decomposed |
| Definition 4.1 (Action sequence $a \in \{rf,rs,lf,ls\}^t$, L623–625) | `StepAction`, `actionAtStep`, `actionSeqOfCoins`, `IsValidActionSeq` | Formalized |
| Definition 4.2 (Sequence unitary $U(a)$, L627–631) | `actionSucceeded`, `seqUnitary`, `seqPrefixUnitary` | Formalized |
| Observation 4.3 (`obs:sequence-actions`, L674–682) | `obs_sequence_actions_literal_counterexample`, `absAngleDiff_seqUnitary_step`, `absAngleDiff_seqUnitary_step_of_zero` | Disproved literal index-$i$ guard; proved index-$(i-1)$ repair (see Notes) |
| Lemma 4.4 (Unlabeled independence lemma, L690–696) | `coinsToStepSignEquiv`, `stepSignBool_map_uniform`, `stepSign_marginal_prob`, `stepSign_iIndepFun` | Proved |
| Lemma 4.5 (`lem:random-walk-upper-bound`, L699–720) | `lem_random_walk_upper_bound_literal_counterexample`, `coinsToParitySignEquiv`, `absAngleDiff_coinsOp_eq_parityWalk`, `absAngleDiff_coinsOp_distrib` | Disproved literal pointwise equality; proved parity-sign bijection & distributional repair (see Notes) |
| Lemma 4.6 (`lem:prob-bound`, L728–742) | `prob_abs_rademacher_sum_lt` | Proved (for all $0 < \delta \le 1$) |
| Lemma 4.7 (`lem:reflection-rotation-identity`, L746–760) | `GoodCoins`, `prob_goodCoins`, `prob_absAngleDiff_coinsOp_le` | Proved (for all $0 < \delta \le 1$) |
| Lemma 4.8 (`lem:z-0-gives-identity`, L770–777) | `robustZeroOracleOp_apply_of_eval_false` | Proved (for $t \ge 1$) |
| Lemma 4.9 (`lem:robust-0-oracle-concentration`, L783–801) | `prob_norm_robustZeroOracle_sub_ket_le` | Proved |
| Lemma 4.10 (`lem:modify-only-output`, L805–811) | `robustZeroOracleOp_eq_prodState_of_eval_true` | Proved |
| Lemma 4.11 (`lem:robust-0-oracle-concentration-all`, L814–839) | `norm_zControlledS_robustZero_sub_le`, `norm_robustZeroOracle_sub_le_of_good`, `prob_norm_robustZeroOracle_sub_le` | Proved |
| Theorem 4.12 (`thm:bound-full-state`, L844–903) | `norm_robustFullOracle_sub_le_of_good`, `prob_norm_robustFullOracle_sub_le` | Proved |
| Algorithm 3 (`alg:robust-0-oracle-multi`, L924–937) | `robustMultiZeroOracleUnitary`, `multiCoinsChannel_eq_avg`, `robustMultiZeroOracleChannel_eq_avg` | Formalized & channel-linked |
| Algorithm 4 (`alg:robust-full-oracle-multi`, L939–954) | `robustMultiFullOracleUnitary`, `robustMultiFullOracleOp`, `robustMultiFullOracleUnitary_entry` | Formalized & block-factored |
| Theorem 5.1 (`thm:bound-non-bool-function`, L956–970) | `norm_tensorPairs_sub_le`, `norm_robustMultiFullOracleAux_sub_le_of_good`, `norm_robustMultiFullOracle_sub_le_of_good`, `prob_norm_robustMultiFullOracle_sub_le` | Proved |
| Theorem 6.1 (`thm:bound-algorithm`, L988–1008) | `idealAlgUnitary`, `robustAlgUnitary`, `norm_robustAlg_sub_le_of_good`, `prob_goodAlgTraj`, `prob_norm_robustAlg_sub_le` | Proved |
| Corollary 6.2 (Trace-distance bound, L1016–1029) | `robustMultiFullOracleAuxChannel`, `robustAlgChannel`, `robustAlgChannel_eq_avg`, `isDensityMatrix_robustAlgChannel`, `traceDistance_robustAlg_le` | Proved |
| Joint non-vacuity witness | `main_theorems_nonvacuous` | Proved ($n=m=q=2$, $p=1/3$, non-constant $f$) |

## Formalization Notes

During formalization of `arXiv:2411.04931`, two intermediate statements in Section 4 required minor statement-level refinements; in both cases all downstream results (Lemma 4.7 through Theorem 2.1) hold unconditionally without change:

1. **Observation 4.3 (`obs:sequence-actions`, `main.tex:674–682`, `arXiv:2411.04931`)**:
   - The compiled statement guards the step update on $\Phi(U(a_1, \dots, a_i)\lvert z, + \rangle, \lvert z, + \rangle) \neq 0$ (using index $i$ rather than $i - 1$).
   - **Counterexample**: For $n = 1$, $f \equiv 1$, $t = 2$, and the valid sequence $a = (rs, rf)$ (coin flips $(1, 0)$) at $i = 1$, we have $\Phi(U(a_1)\lvert z, + \rangle, \lvert z, + \rangle) = \pi/4 \neq 0$ and $a_1 = rs$, whereas $\Phi(U()\lvert z, + \rangle, \lvert z, + \rangle) - \pi/(2t) = 0 - \pi/4 = -\pi/4 \neq \pi/4$. Formalized as `obs_sequence_actions_literal_counterexample`.
   - **Repair**: Conditioning on the pre-step angle $\Phi(U(a_1, \dots, a_{i-1})\lvert z, + \rangle, \lvert z, + \rangle) \neq 0$ makes the step update exact (`absAngleDiff_seqUnitary_step`), complemented by the zero-angle case $\Phi(U(a_1, \dots, a_{i-1})\lvert z, + \rangle, \lvert z, + \rangle) = 0 \implies \Phi(U(a_1, \dots, a_i)\lvert z, + \rangle, \lvert z, + \rangle) = \pi/(2t)$ (`absAngleDiff_seqUnitary_step_of_zero`).

2. **Lemma 4.5 (`lem:random-walk-upper-bound`, `main.tex:699–720`, `arXiv:2411.04931`)**:
   - The compiled statement claims the pointwise equality $\Phi(U(a)\lvert z, + \rangle, \lvert z, + \rangle) = \frac{\pi}{2t} \left|\sum_{i=1}^t X_i\right|$ for a fixed valid sequence $a$ with $X_i = +1$ if $a_i \in \{rf, ls\}$ and $-1$ otherwise (an author note at `main.tex:718` flags that this formula needed verification).
   - **Counterexample**: For $n = 1$, $f \equiv 1$, $t = 2$, and the valid sequence $a = (rs, rf)$ (coin flips $(1, 0)$), we have $\Phi(U(a)\lvert z, + \rangle, \lvert z, + \rangle) = \pi/2$, whereas $X_1 = -1$ and $X_2 = +1$ give $\frac{\pi}{4}|X_1 + X_2| = 0$ (refuting both equality and upper bound pointwise). Formalized as `lem_random_walk_upper_bound_literal_counterexample`.
   - **Repair**: Expanding the exact signed-angle recurrence $\alpha_0 = 0$, $\alpha_r = (-1)^{c_r}\alpha_{r-1} + \frac{\pi}{2t}$ yields $\alpha_t = \frac{\pi}{2t}\sum_{j=1}^t (-1)^{\sum_{k > j} c_k}$. Defining the explicit bijection `coinsToParitySignEquiv` ($Z_j(c) = (-1)^{c_1 + \sum_{k > j} c_k} \in \{\pm 1\}$) gives the exact pointwise identity $\Phi(U(c)\lvert z, + \rangle, \lvert z, + \rangle) = \frac{\pi}{2t}\left|\sum_{j=1}^t Z_j(c)\right|$ (`absAngleDiff_coinsOp_eq_parityWalk`) and exact distributional equality with the symmetric random walk $\frac{\pi}{2t}\left|\sum_{j=1}^t X_j\right|$ under uniform coin flips (`absAngleDiff_coinsOp_distrib`), recovering Lemma 4.7 and all subsequent theorems verbatim.

3. **Minor proof-level clarifications preserving the source statements**:
   - **Lemma 4.6 (`lem:prob-bound`, `main.tex:728–742`)**: The source proof invokes a multiplicative Chernoff bound; the formalization proves the exact stated bound directly via Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`), which holds unconditionally for all $t \ge 1$ and $0 < \delta \le 1$ (strengthening Lemma 4.7 from $\delta \le 1/5$ to all $0 < \delta \le 1$).
   - **Theorem 5.1 (`thm:bound-non-bool-function`, `main.tex:958`)**: The source statement contains a typographical superscript $O_f^t$ in place of the ideal oracle $O_f$; the formalization uses the intended ideal multi-bit oracle `multiOracleUnitary f`.
   - **Theorem 6.1 (`thm:bound-algorithm`, `main.tex:997`)**: In the hybrid argument, replacing ideal queries from the right (via induction on $q$ in `norm_robustAlg_sub_le_of_good`) keeps the scratchpad register cleanly in $\lvert 0^m \rangle_S$ at every replacement step and avoids perturbing the scratchpad before later ideal queries. The theorem statement itself holds verbatim.
