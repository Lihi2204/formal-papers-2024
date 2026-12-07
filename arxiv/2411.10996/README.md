# Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Xinyu Mao, Guangxu Yang, and Jiapeng Zhang**,
*Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing*
(`arXiv:2411.10996v1`), proving the optimal $\Omega(n / k + k)$ distributional and randomized
communication lower bounds for $(k - 1)$-round pointer chasing under standard Lean axioms.

## Source & Attribution

- **Title**: *Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing*
- **Author(s)**: Xinyu Mao, Guangxu Yang, Jiapeng Zhang
- **Copyright**: Copyright © 2024 Xinyu Mao, Guangxu Yang, Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10996 (`arXiv:2411.10996v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For $n \ge 1$ and $k \ge 2$, Alice and Bob receive pointer tables $f_A, f_B \in [n]^n$ and seek to
compute the parity $\mathrm{PC}_k(f_A, f_B) = \mathrm{pt}_k(f_A, f_B) \bmod 2$ of the $k$-step
alternating pointer trajectory starting from vertex $1$, using a $(k - 1)$-round protocol in which
Alice speaks first. Replacing classical round elimination and Lifting gadgets with a tree-walk
*Decomposition and Sampling* process $\mathsf{DS}(\Pi)$ built on Göös–Pitassi–Watson
density-restoring partitions, Mao, Yang, and Zhang establish the tight $\Omega(n / k + k)$ lower
bound on both uniform distributional and two-sided-error randomized communication complexity.

Every self-contained mathematical definition, algorithm, claim, lemma, theorem, and appendix
result in `Introduction.tex`, `Preliminaries.tex`, `Proof.tex`, and `appendix.tex` of
`arXiv:2411.10996v1` (note that `main.tex:72` writes `\input{introduction}` in lowercase while the
staged archive provides `Introduction.tex`) is formalized without `sorry` under standard Lean axioms
on canonical communication-protocol and min-entropy carriers from `Cslib`, `CslibFrontier`, and
`PaperLib`:

- **Reusable `PaperLib` modules (`namespace PaperLib.CommunicationComplexity`)**:
  - `PaperLib.Computability.CommunicationComplexity.PointerChasing`: pointer trajectory
    `pointerAt`, `pointerParity`, `pointerChase`, parity fiber bounds, internal-vertex rectangle
    factorization (`reachesNode_iff_mem_rect`, `setOf_reachesNode_eq_prod`), speaker-turn round
    complexity (`StartsWithAlice`, `roundsFrom`, `roundsFrom_le_depth`), and round-padding
    normalization (`padToExactRounds`).
  - `PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition`: projected flat
    distributions (`flatProjPMF`), `minEntropyDeficiency`, `IsGammaDense`, equivalence with
    `Cslib.Communication.Lifting.IsDense`, full greedy density-restoring partition
    (`greedyDensityPartition`, `isDensityRestoringPartition_greedyDensityPartition`,
    `exists_densityRestoringPartition`), `binary_partition_logb_le_one`, and universal tail-entropy
    inequality `sum_mul_logb_inv_tail_le`.
- **Paper modules (`namespace Papers.arxiv_2411_10996`)**:
  - `Papers/arxiv_2411_10996/Defs.lean`: Section 1–2 definitions, Lemma 2.3, Fact 2.4, Appendix A,
    accuracy-to-error complementarity (`protocolAccuracy_add_distributionalError`), and numerical
    bounds for $\gamma = 1 - \frac{0.1}{\log_2 n}$ (`gammaParam`).
  - `Papers/arxiv_2411_10996/DecompositionSampling.lean`: Algorithm 1 (`dsPMF`, `dsPieces`,
    `avgFixedSize`), Lemma 3.2 (`lem_invariant`), and subscript witness
    (`not_lem_invariant_pt_r`).
  - `Papers/arxiv_2411_10996/AccuracyFixedSize.lean`: single-round exit decomposition
    (`dsRoundExit`), Claim 3.4 (`claim_hard_part`, `claim_hard_part_even`), odd-$n$ witness
    (`not_claim_hard_part_odd`), Claim 3.5 (`claim_bad_probability`), and Lemma 3.3
    (`lem_accuracy`, `lem_accuracy_even`).
  - `Papers/arxiv_2411_10996/FixedSizeBound.lean`: Lemma 3.6 (`lem_fixed_size`,
    `lem_fixed_size_rounds`, `lem_fixed_size_of_two_mul_rounds_le`), Remark 3.7
    (`rem_fixed_size_gammaParam`, `rem_fixed_size_gammaParam_rounds`,
    `rem_fixed_size_gammaParam_of_two_mul_rounds_le`), rational bound `two_thirds_lt_log_two`, and
    Eq. (4) witness (`not_equ_decrement_2_le_one`).
  - `Papers/arxiv_2411_10996/MainTheorem.lean`: Theorem 1.2 / 3.1 (`thm_main_distributional`),
    Corollary 1.3 (`thm_main_randomized_publicCoin`, `thm_main_randomized_privateCoin`),
    at-most-$(k - 1)$-round bounds (`cc_add_rounds_ge_of_roundComplexity_le`,
    `publicCoin_cc_add_rounds_ge_of_roundComplexity_le`), 2-round upper-bound protocol
    (`twoRoundChaseProtocol`, `exists_two_round_protocol_cc_independent_of_k`), and unconditional
    joint non-vacuity witnesses (`nonvacuity_thm_main_distributional`,
    `nonvacuity_thm_main_randomized`).

Two unproven external-application corollaries in `Introduction.tex:70-79` (direct sum extension
of pointer chasing citing Feigenbaum et al., ICALP 2009, and exponential separations in local
differential privacy citing Joseph, Mao, and Roth, FOCS 2020) briefly state downstream
consequences of Corollary 1.3 without defining either external model or giving proofs in the
paper; those external reductions lie outside the paper's self-contained protocol model.

## Declaration Fidelity Table

| Source Item | Location | Lean Declaration | Module | Upstream Carriers | Status | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Def 1.1 ($\mathrm{pt}_r, \mathrm{PC}_k$) | `Introduction.tex:8-19` | `Papers.arxiv_2411_10996.pointerAt`, `pointerChase` | `Defs.lean` | `PaperLib.CommunicationComplexity.pointerChase` | Verified | $0$-indexed `Fin n → Fin n` |
| Thm 1.2 / Thm 3.1 | `Introduction.tex:48-55`, `Proof.tex:2-8` | `Papers.arxiv_2411_10996.thm_main_distributional` | `MainTheorem.lean` | `Cslib.Communication.Protocol` | Verified | All $n \ge 1, k \ge 2$ |
| Cor 1.3 (Public / Private) | `Introduction.tex:57-62` | `Papers.arxiv_2411_10996.thm_main_randomized_publicCoin`, `thm_main_randomized_privateCoin` | `MainTheorem.lean` | `Cslib.Communication.PublicCoin`, `PrivateCoin` | Verified | Via Yao's principle |
| Def 2.1 ($H_\infty, D_\infty$) | `Preliminaries.tex:15-25` | `Papers.arxiv_2411_10996.minEntropy`, `minEntropyDeficiency` | `Defs.lean` | `Cslib.Probability.PMF.minEntropy` | Verified | Exact |
| Def 2.2 ($\gamma$-dense) | `Preliminaries.tex:29-32` | `Papers.arxiv_2411_10996.IsGammaDense` | `Defs.lean` | `Cslib.Communication.Lifting.IsDense` | Verified | Equivalent on flat PMFs |
| Lem 2.3 & App. A | `Preliminaries.tex:45-58`, `appendix.tex:4-63` | `Papers.arxiv_2411_10996.lemma_density_restoring_partition`, `greedy_density_restoring_partition` | `Defs.lean` | `PaperLib.CommunicationComplexity.greedyDensityPartition` | Verified | Fixed $J$ across loop |
| Fact 2.4 | `Preliminaries.tex:78-80` | `Papers.arxiv_2411_10996.fact_internal_vertex_rectangle` | `Defs.lean` | `PaperLib.CommunicationComplexity.setOf_reachesNode_eq_prod` | Verified | Exact |
| Alg 1 ($\mathsf{DS}$) | `Proof.tex:42-91` | `Papers.arxiv_2411_10996.dsPMF`, `dsPieces`, `avgFixedSize` | `DecompositionSampling.lean` | `PMF`, `Protocol` | Verified | Exact rectangle weights |
| Lem 3.2 ($\diamondsuit, \clubsuit, \heartsuit, \spadesuit$) | `Proof.tex:93-136` | `Papers.arxiv_2411_10996.lem_invariant` | `DecompositionSampling.lean` | `DSLoopInvariant` | Verified | Sharp $\mathrm{pt}_{r-1} = z_{r-1}$ |
| Lem 3.3 | `Proof.tex:146-152` | `Papers.arxiv_2411_10996.lem_accuracy`, `lem_accuracy_even` | `AccuracyFixedSize.lean` | `protocolAccuracy` | Verified | General $\lfloor(n+1)/2\rfloor n^{-\gamma}$ + even $n$ |
| Claim 3.4 | `Proof.tex:159-164` | `Papers.arxiv_2411_10996.claim_hard_part`, `claim_hard_part_even` | `AccuracyFixedSize.lean` | `flatProjPMF_singleton_le_rpow` | Verified | General + even $n$ |
| Claim 3.5 | `Proof.tex:165-167` | `Papers.arxiv_2411_10996.claim_bad_probability` | `AccuracyFixedSize.lean` | `dsPMF` | Verified | Exact |
| Lem 3.6 & Rem 3.7 | `Proof.tex:241-250` | `Papers.arxiv_2411_10996.lem_fixed_size`, `lem_fixed_size_rounds`, `rem_fixed_size_gammaParam` | `FixedSizeBound.lean` | `sum_mul_logb_inv_tail_le` | Verified | Literal $3/30$ for $2r \le \mathrm{CC}$; $2 + (\ln 2)^{-1} / 35$ general |

## Formalization Notes

All adjustments below are local refinements whose downstream proof structure and main
$\Omega(n / k + k)$ theorems remain completely intact:

1. **Loop-invariant pointer index in Lemma 3.2 and leaf round-end in Algorithm 1
   (`Proof.tex:55, 66, 74, 85, 100`, `arXiv:2411.10996v1`)**:
   Item ($\spadesuit$) in the statement of Lemma 3.2 writes $\mathrm{pt}_r(f_A, f_B) = z_r$,
   whereas Algorithm 1's inline invariant comment (`Proof.tex:48`) and the proof of Lemma 3.2
   (`Proof.tex:117-134`) establish $\mathrm{pt}_{r - 1}(f_A, f_B) = z_{r - 1}$ (since $r$ starts at
   $1$ with $\mathrm{pt}_0 = 0$ fixed, and increments from $\rho$ to $\rho + 1$ only when Round
   $\rho$ ends and $\mathrm{pt}_\rho$ becomes fixed). On $n = 4$, a $2$-bit Round-1 Alice protocol
   produces an intermediate rectangle after Iteration 1 with $r = 1$ on which $\mathrm{pt}_1$ takes
   multiple values (`Papers.arxiv_2411_10996.not_lem_invariant_pt_r`), while
   $\mathrm{pt}_{r - 1} = z_{r - 1}$ holds throughout (`Papers.arxiv_2411_10996.lem_invariant`).
   In addition, `dsAliceChildren` and `dsBobChildren` trigger the round-end step on leaf children
   as well as speaker switches (whereas `Proof.tex:55, 66, 74, 85` checks only
   $\mathsf{owner}(u_{\boldsymbol{b}}) = \mathsf{Bob}/\mathsf{Alice}$), ensuring that at
   termination $r = k$ and the $\mathsf{bad}$ check $z_{k - 1} \notin J_{\mathrm{other}}$ executes
   for the final $(k - 1)$-th round as required by Claims 3.4 and 3.5 (`Proof.tex:187, 201-205`).
2. **Odd-$n$ parity count in Claim 3.4 and Lemma 3.3 (`Proof.tex:150, 162, 195`,
   `arXiv:2411.10996v1`)**:
   Line 195 bounds $|\{\sigma \in [n] : \sigma \bmod 2 = b^*\}| \le n / 2$, which holds with
   equality for even $n$ (`Papers.arxiv_2411_10996.claim_hard_part_even`,
   `Papers.arxiv_2411_10996.lem_accuracy_even`), whereas for odd $n$ the odd $1$-indexed parity
   class has $(n + 1) / 2$ elements. On $n = 3, k = 2$, the $1$-round protocol outputting `true`
   has $\mathsf{bad} = \mathrm{false}$ on all output rectangles and achieves accuracy
   $2 / 3 > 3^{1 - \gamma} / 2$ (`Papers.arxiv_2411_10996.not_claim_hard_part_odd`). Replacing
   $n / 2$ by $\lfloor (n + 1) / 2 \rfloor$ (`Papers.arxiv_2411_10996.claim_hard_part`,
   `Papers.arxiv_2411_10996.lem_accuracy`) holds for all $n \ge 2$ and still satisfies
   $\lfloor (n + 1) / 2 \rfloor n^{-\gamma} \le 243 / 400 < 2 / 3$ for every $n \ge 16$ (even or
   odd).
3. **Base-$2$ logarithm constant in Eq. (4), Lemma 3.6, and Remark 3.7 (`Proof.tex:245, 249,
   288-290`, `arXiv:2411.10996v1`)**:
   Equation (4) (`Proof.tex:288-290`) bounds $\sum_{j=1}^m p_j \log_2(1 / \sum_{v \ge j} p_v) \le
   \int_0^1 \log_2(1 / (1 - x))\,dx \le 1$; while the natural-logarithm integral equals $1$, the
   base-$2$ integral equals $(\ln 2)^{-1} \approx 1.4427$, and already for $m = 10$ uniform weights
   $p_j = 1 / 10$ the sum exceeds $1$ (`Papers.arxiv_2411_10996.not_equ_decrement_2_le_one`).
   This $(\ln 2)^{-1}$ slack enters the density-increment recurrence directly (`Proof.tex:294-325`):
   replacing Eq. (4) with the sharp bound $(\ln 2)^{-1}$
   (`PaperLib.CommunicationComplexity.sum_mul_logb_inv_tail_le`) yields the round-aware bound
   $((1 + (\ln 2)^{-1})\,\mathrm{CC}(\Pi) + r(\Pi)) / ((1 - \gamma)\log_2 n)$
   (`Papers.arxiv_2411_10996.lem_fixed_size_rounds`,
   `Papers.arxiv_2411_10996.rem_fixed_size_gammaParam_rounds`). Whenever $2\,r(\Pi) \le \mathrm{CC}(\Pi)$,
   this recovers the paper's literal constant $3$ (`Papers.arxiv_2411_10996.lem_fixed_size_of_two_mul_rounds_le`)
   and $30\,\mathrm{CC}(\Pi)$ (`Papers.arxiv_2411_10996.rem_fixed_size_gammaParam_of_two_mul_rounds_le`);
   for general protocols (including $1$-bit-per-round protocols where $r(\Pi) = \mathrm{CC}(\Pi)$),
   the recurrence gives $2 + (\ln 2)^{-1} < 3.5$ (`Papers.arxiv_2411_10996.lem_fixed_size`) and
   $10(2 + (\ln 2)^{-1})\,\mathrm{CC}(\Pi) \le 35\,\mathrm{CC}(\Pi)$
   (`Papers.arxiv_2411_10996.rem_fixed_size_gammaParam`).
4. **Loop-variable convention in Appendix A (`appendix.tex:30`, `arXiv:2411.10996v1`) and exact round
   complexity (`Preliminaries.tex:83-85`, `Proof.tex:345`)**:
   The proof of Lemma 2.3 (`appendix.tex:38-63`) keeps $J$ fixed across iterations so each piece
   $X^i$ is $\gamma$-dense on $J \setminus I_i$, whereas mutating $J := J \setminus I_i$ across
   loop iterations (`appendix.tex:30`) would evaluate subsequent pieces on a smaller coordinate set
   (`Papers.arxiv_2411_10996.mutated_J_violates_density_restoring`,
   `Papers.arxiv_2411_10996.mutated_J_two_step_violates_density_restoring`). Similarly, `Preliminaries.tex:83-85`
   defines round complexity as the exact round count $r = k - 1$, giving $\mathrm{CC}(\Pi) \ge k - 1$
   and $\Omega(n / k + k)$ for all $n \ge 1, k \ge 2$ (`Papers.arxiv_2411_10996.thm_main_distributional`);
   for protocols with *at most* $k - 1$ rounds we also prove
   $\mathrm{CC}(\Pi) + (k - 1) = \Omega(n / k)$ (`Papers.arxiv_2411_10996.cc_add_rounds_ge_of_roundComplexity_le`)
   and witness why $+ k$ requires exact round count (`Papers.arxiv_2411_10996.exists_two_round_protocol_cc_independent_of_k`).
