# Formalization of *A Reinforcement Learning based Reset Policy for CDCL SAT Solvers* (`arXiv:2404.03753`)

Lean 4 formalization of all mathematical definitions, theorems, observations, and corollaries in
Chunxiao Li, Charlie Liu, Jonathan Chung, Zhengyang Lu, Piyush Jha, and Vijay Ganesh,
*A Reinforcement Learning based Reset Policy for CDCL SAT Solvers* (`arXiv:2404.03753`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A Reinforcement Learning based Reset Policy for CDCL SAT Solvers*
- **Author(s)**: Chunxiao Li, Charlie Liu, Jonathan Chung, Zhengyang Lu, Piyush Jha, Vijay Ganesh
- **Copyright**: (c) 2024 the author(s); source TeX line 42 retains the unedited LIPIcs template placeholder `\Copyright{Jane Open Access and Joan R. Public}`
- **Source**: https://arxiv.org/abs/2404.03753 (`arXiv:2404.03753`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition and theoretical claim in the compiled paper
(`main.tex`, Sections 2–4) is formalized in
`namespace Papers.arxiv_2404_03753`, reusing canonical upstream libraries:

- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.Literal`,
    `Cslib.Logic.PL.CNF.IsProof`, `Cslib.Logic.PL.CNF.RefutableInSize`,
    `Cslib.Logic.PL.CNF.IsProof.restrictBy`, `Cslib.Logic.PL.CNF.pigeonhole`, and
    `Cslib.Logic.PL.CNF.two_pow_le_of_refutableInSize_pigeonhole` (exponential resolution lower
    bound for pigeonhole formulas, used to prove the hard-core lower bound on pitfall formulas).
  - `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Index`, `BanditStep`, `empiricalMean`, and
    `pullCount` (linked directly to `swUcbScore` via `swUcbScore_eq_ucb1Index`).
- **`TauCeti` & `Mathlib`**:
  - `ProbabilityTheory.betaMeasure`, `TauCeti.Probability.integral_id_betaMeasure`, and
    `TauCeti.Probability.variance_id_betaMeasure` (used for the Beta mean, variance, and Section
    4.2 limit/perturbation bounds).

Section 5 of `main.tex` consists solely of empirical solver benchmarks (Kissat, MapleSAT, CaDiCaL,
SBVA_CaDiCaL on SAT Competition 2022/2023 and Satcoin) and contains no mathematical theorems.

## Modules

| Module | Role |
| :--- | :--- |
| `Papers.arxiv_2404_03753.BetaDecay` | Section 2–3 bandit reset models (`rw_glr`, EMA, UCB/SW-UCB, decaying Thompson sampling) and all Section 4.2 Beta distribution bounds (`obs:beta_var`, `obs:beta_mean_large`, counterexample and sharp repairs for `obs:beta_mean_constant`). |
| `Papers.arxiv_2404_03753.CDCLCore` | Resolution-based CDCL core on `Cslib.Logic.PL.CNF`: trails, deterministic unit propagation, and Last-UIP conflict analysis with soundness and novelty proofs. |
| `Papers.arxiv_2404_03753.CDCLSolver` | VSIDS ordering, traditional restarts, full resets (and equivalence to zero-activity random tie-breaking), `k`-partial resets, CDCL execution, resolution simulation, and the `(2 * N + 1) ^ k` bounded-depth conflict cap. |
| `Papers.arxiv_2404_03753.PitfallFormula` | Explicit pitfall formula family `pitfallFormula m` (`N = 2m(m+1) + 2m` variables), polynomial clause count `O(m^4)`, linear-size `4m + 1` resolution refutation, and exponential hard-core lower bound `2^(m/24)`. |
| `Papers.arxiv_2404_03753.PitfallLower` | Phase-2 absorbing trap invariant `TrappedInv` for restarts and `Ω(N)`-partial resets. |
| `Papers.arxiv_2404_03753.PitfallGadget` | Shared unit-propagation, easy-selector conflict, and partial-reset order-preservation lemmas. |
| `Papers.arxiv_2404_03753.PitfallEntry` | Phase-1 pre-trap invariant `PreTrapInv` and deterministic exponential conflict lower bound `pitfall_lower_bound_of_prefix_trigger`. |
| `Papers.arxiv_2404_03753.PitfallUpper` | Deterministic per-window progress dichotomy `partialReset_window_progress` and bounded-depth conflict count `preDepthLeCount_le`. |
| `Papers.arxiv_2404_03753.Separation` | Finite-space uniform probability, supermartingale tail proof `partialReset_failure_prob_le`, all Section 4.1 separation theorems/observations/corollaries, and the `m = 4` non-vacuity witness. |

## Theorem and Definition Map

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2404_03753` |
| :--- | :--- |
| Definition: Full Reset (`main.tex:139-141`) | `applyFullReset`, `ResetPolicy.fullReset` |
| Definition: ($k$-)Partial Reset (`main.tex:143-145, 224`) | `applyPartialReset`, `ResetPolicy.partialReset`, `partialReset_preserves_topK`, `partialReset_zero`, `partialReset_ge_card` |
| UCB1 & SW-UCB (`main.tex:171, 220`) | `ucbScore`, `swUcbScore`, `swUcbScore_eq_ucb1Index` |
| Definition: `rw_glr` (`main.tex:193-199`) & EMA (`main.tex:215`) | `ResetArm`, `rwGlr`, `emaUpdate`, `emaUpdate_mem_Icc` |
| Thompson sampling with decaying shape parameters (`main.tex:217`) | `ThompsonParams`, `thompsonDecayStep`, `thompsonDecaySeq`, `thompsonDecaySeq_pos`, `thompsonDecaySeq_sum_succ` |
| Full reset vs. zero-activity random tie-breaking (`main.tex:240`) | `fullReset_eq_zeroActivity_randomTie`, `applyPartialReset_zero_eq_applyFullReset`, `runSolver_partialReset_zero` |
| Theorem `thm:vinyals20hard` — Vinyals' Theorem (`main.tex:234-236`) | `vinyals_theorem` |
| Theorem `thm:li` — Li et al.'s Theorem (`main.tex:242-244`) | `li_et_al_theorem` |
| Corollary 1 — Restarts exponentially weaker than full resets (`main.tex:248-250`) | `corollary_restarts_weaker_than_fullReset` |
| Observation `obs:partial_upper` — $O(1)$ polynomial & $O(\log n)$ quasi-polynomial (`main.tex:255-257`) | `observation_partialReset_upper_const`, `observation_partialReset_upper_log` |
| Observation `obs:partial_lower` — $\Omega(n)$-partial resets exponential (`main.tex:265-267`) | `observation_partialReset_lower` |
| Corollary 2 — $\exists k \in (0, n]$, restarts weaker than $k$-partial resets (`main.tex:271-273`) | `corollary_restarts_weaker_than_partialReset` |
| Corollary 3 — $\exists k \in (0, n]$, full resets stronger than $k$-partial resets (`main.tex:275-277`) | `corollary_fullReset_stronger_than_partialReset` |
| Geometric-series bound $\le \frac{1}{1-d}$ (`main.tex:302`) | `geometric_series_bound_eq`, `decayed_seq_le_geom`, `thompsonDecaySeq_le_inv_one_sub`, `thompsonDecaySeq_lt_inv_one_sub_of_unit_prior` |
| Beta mean & variance (`main.tex:304-308`) | `beta_mean_eq`, `beta_variance_eq`, `beta_variance_le_inv_four_mul` |
| Observation `obs:beta_var` (`main.tex:312-315`) | `observation_beta_variance_tendsto_zero_left`, `observation_beta_variance_tendsto_zero_right` |
| Observation `obs:beta_mean_large` (`main.tex:319-322`) | `observation_beta_mean_diff_tendsto_zero`, `observation_beta_mean_diff_tendsto_zero_betaMeasure` |
| Observation `obs:beta_mean_constant` (`main.tex:326-329`, see Formalization Notes) | `observation_beta_mean_constant_counterexample`, `observation_beta_mean_constant_of_le`, `observation_beta_mean_constant_betaMeasure_of_le`, `observation_beta_mean_constant_max_step`, `observation_beta_mean_constant_of_lower_bound`, `beta_mean_decayed_failure_shift_gt` |
| Unconditional non-vacuity witness | `nonvacuity_pitfall_separation` |

## Formalization Notes

1. **Additional side condition needed for Observation `obs:beta_mean_constant` (`main.tex:326-329`, `arXiv:2404.03753`)**:
   The compiled statement reads: *"For $\alpha, \beta < c$ where $c$ is a positive constant,
   $\frac{\alpha}{\alpha+\beta} - \frac{\alpha}{\alpha+\beta+1} > \frac{1}{4c+2}$."*
   Without relating $\alpha$ to $\beta$ (or bounding $\alpha$ away from $0$), this inequality does
   not hold for all $0 < \alpha, \beta < c$, even under the standard Thompson sampling range
   $1 \le \alpha, \beta < c$: taking $c = 4$, $\alpha = 1$, $\beta = 3$ gives
   $\frac{1}{4} - \frac{1}{5} = \frac{1}{20} < \frac{1}{18} = \frac{1}{4c+2}$.
   We prove this counterexample under standard Lean axioms in
   `Papers.arxiv_2404_03753.observation_beta_mean_constant_counterexample` (both algebraically and
   for `ProbabilityTheory.betaMeasure`) and establish three sharp repaired forms capturing the
   authors' intended exploratory lower bound:
   - `observation_beta_mean_constant_of_le` (and `observation_beta_mean_constant_betaMeasure_of_le`):
     under $0 < \beta \le \alpha < c$ (matching the $\alpha \gg \beta$ regime of the preceding
     `obs:beta_mean_large`), the exact bound $\frac{1}{4c+2}$ holds strictly;
   - `observation_beta_mean_constant_max_step`: for all $0 < \alpha, \beta < c$ with no ordering
     assumption, the larger of the failure shift ($\beta \mapsto \beta + 1$) and success shift
     ($\alpha \mapsto \alpha + 1$) strictly exceeds $\frac{1}{4c+2}$;
   - `observation_beta_mean_constant_of_lower_bound`: for any $0 < a_0 \le \alpha < c$ and
     $0 < \beta < c$, the failure shift strictly exceeds $\frac{a_0}{2c(2c+1)}$;
   - `beta_mean_decayed_failure_shift_gt`: multiplicative decay $0 < d < 1$ strictly amplifies the
     failure mean shift relative to the undecayed update.

2. **Blank definition body for `rw_glr` (`main.tex:193-194`) and reward-threshold polarity (`main.tex:178` vs. `main.tex:215`)**:
   In `main.tex`, the `\begin{definition}[restart window local learning rate(\rwglr{})]`
   environment at lines 193–194 has an empty body; the immediately following paragraph
   (`main.tex:199`) defines `rw_glr` as the normalized rate of learned clauses generated per
   decision, which we formalize directly as `Papers.arxiv_2404_03753.rwGlr`. Note also that
   Figure 1's caption (`main.tex:178`) defines success as `\rwglr{} > EMA_\rwglr{}` (higher
   learning rate is better, matching `main.tex:199`), whereas the prose at `main.tex:215` reverses
   the inequality sign.

3. **Explicit pitfall formula family for Section 4.1 (`main.tex:230-280`)**:
   Because the paper summarizes the separation theorems qualitatively by citing Vinyals (2020) and
   Li et al. (2020), we construct a self-contained explicit pitfall family `pitfallFormula m` on
   $N = 2m(m+1) + 2m$ variables embedding `Cslib.Logic.PL.CNF.pigeonhole (m + 1) m`, which gives a
   linear-size $4m + 1$ resolution refutation, an exponential $2^{\lfloor m/24 \rfloor} = 2^{\Omega(\sqrt{N})}$
   lower bound for restarts and $\Omega(N)$-partial resets ($k \ge m(m+1) + 2m$) except with
   probability $\le (3/4)^{m-2}$, a polynomial $4mN + 2$ upper bound for full resets, an
   $(2N+1)^C + 4mN + 1$ polynomial upper bound for $O(1)$-partial resets, and a quasi-polynomial
   $(2N+1)^{C \lfloor \log_2 N \rfloor} + 4mN + 1$ upper bound for $O(\log N)$-partial resets, all
   with failure probability $\le e^{-m}$.
