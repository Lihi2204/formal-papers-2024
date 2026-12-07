# The $(n,k)$ Game with Heterogeneous Agents (`arXiv:2409.09364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hsin-Lun Li, *"The $(n,k)$ game with heterogeneous agents"* (`arXiv:2409.09364v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: The $(n,k)$ game with heterogeneous agents
- **Author**: Hsin-Lun Li
- **arXiv Identifier**: `arXiv:2409.09364v1` (<https://arxiv.org/abs/2409.09364>)
- **Copyright & License**: Original paper copyright (c) 2024 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original author is implied.

## Scope & Summary

All compiled definitions, intermediate lemmas, and main theorems of `arXiv:2409.09364v1` are formalized inside `namespace Papers.arxiv_2409_09364` under standard Lean axioms:

1. **Game Model & Combinatorial Identities** (`Papers/arxiv_2409_09364/Basic.lean`): binary opinion configurations `Fin n → Bool`, the five heterogeneous agent roles (`rejector`, `consentor`, `randomFollower`, `majorityFollower`, `minorityFollower`), independent Bernoulli initial opinion distributions, single-agent asynchronous Markov transition kernels on the complete social graph, the single-step pairwise disagreement identity (Lemma 7), and consensus at `false` among majority followers when no decision is reached (Lemma 9).
2. **Synchronous $(n, k)$ Game & Exact Waiting Time** (`Papers/arxiv_2409_09364/Synchronous.lean`): synchronous i.i.d. Bernoulli round dynamics (`syncLaw`), geometric law of the decision time $T$, necessary and sufficient condition $n - n_r \geq k$ and $0 < p_i \leq 1$ for every non-rejector $i$ for almost-sure finite-time decision (Lemma 3), and exact expectation $\mathbb{E}[T] + 1 = 1 / q$.
3. **Synchronous Binomial Coupling & Normal Approximation** (`Papers/arxiv_2409_09364/SynchronousNormal.lean`): monotone threshold coupling between heterogeneous product Bernoulli trials and homogeneous binomial tails $\mathrm{Binomial}(n - n_r, p_{\min})$ and $\mathrm{Binomial}(n - n_r, p_{\max})$, together with quantitative Berry–Esseen normal tail approximation bounds trapping $\mathbb{E}[T] + 1$ between $1 / p_{\max}$ and $1 / p_{\min}$ in the large-$(n - n_r)$ regime (Lemma 4).
4. **Asynchronous Game with Random Followers** (`Papers/arxiv_2409_09364/RandomFollower.lean`): almost-sure finite-time decision when at least one consentor is present (Lemma 5), supermartingale and martingale properties of the opinion sum $Z_t$ (Lemma 6), and the optional-stopping decision-probability bound $\mathbb{P}(\text{decision in finite time}) \leq \mathbb{E}[Z_0] / k = (n - n_r) / (2k)$ (Theorem 1).
5. **Asynchronous Game with Majority Followers** (`Papers/arxiv_2409_09364/MajorityFollower.lean`): supermartingale and submartingale properties of the pairwise disagreement sum $W_t$, almost-sure finiteness of the stabilization time (Lemma 8), and the optional-stopping indecision-probability bound $\mathbb{P}(\text{no decision in finite time}) \leq \mathbb{E}[W_0] / (2 n_c (n - n_c)) = \frac{(n - n_c - n_r)(n + n_c + n_r - 1) + 4 n_c n_r}{4 n_c (n - n_c)}$ (Theorem 2).

## Section-to-Module Mapping

| Paper Section / Result | Source Lines (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Model & Roles) | 67–94 | `Basic.lean` | `AgentRole`, `opinionCount`, `opinionSum`, `decided`, `decidedInFiniteTime`, `disagreementCount`, `disagreementSum`, `initOpinionPMF`, `asyncStepPMF`, `asyncKernel` |
| Section 2, Theorem 1 | 99–101 | `RandomFollower.lean` | `prob_decidedInFiniteTime_le_randomFollower` |
| Section 2, Theorem 2 | 108–113 | `MajorityFollower.lean` | `majorityFollower_not_decided_prob_le` |
| Section 3, Lemma 3 | 120–126 | `Synchronous.lean` | `ae_decidedInFiniteTime_iff` |
| Section 3, Lemma 4 (waiting time & normal bounds) | 128–137 | `Synchronous.lean`, `SynchronousNormal.lean` | `integral_syncDecisionTimeNat_add_one`, `average_rounds_sandwich_binomial`, `abs_binomialTailProb_sub_normalTailApprox_le`, `average_rounds_sandwich_normalApprox`, `tendsto_average_rounds_sandwich_normalApprox` |
| Section 3, Lemma 5 (consentor a.s. decision) | 141–147 | `RandomFollower.lean` | `ae_decidedInFiniteTime_of_one_le_consentor` |
| Section 3, Lemma 6 | 151–161 | `RandomFollower.lean` | `supermartingale_opinionSum`, `martingale_opinionSum_of_roleCount_rejector_eq_zero` |
| Section 3, proof of Theorem 1 | 165–173 | `RandomFollower.lean` | `prob_decidedInFiniteTime_le_randomFollower` |
| Section 3, Lemma 7 | 177–191 | `Basic.lean` | `disagreementSum_sub_succ_eq` |
| Section 3, Lemma 8 | 195–205 | `MajorityFollower.lean` | `ae_eventually_eq_of_majorityFollower`, `ae_eventually_eq_of_minorityFollower` |
| Section 3, Lemma 9 | 208–224 | `Basic.lean` | `all_majorityFollowers_false_of_not_decided` |
| Section 3, proof of Theorem 2 | 226–246 | `MajorityFollower.lean` | `majorityFollower_not_decided_prob_le` |
