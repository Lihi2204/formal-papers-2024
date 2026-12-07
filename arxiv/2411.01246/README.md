# CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores (`arXiv:2411.01246`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores*
- **Author(s)**: Shahram Ghandeharizadeh, Sandy Irani, Jenny Lam, Jason Yap
- **Copyright**: Copyright © 2024 Shahram Ghandeharizadeh, Sandy Irani, Jenny Lam, Jason Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01246 (`arXiv:2411.01246v1`); DOI: https://doi.org/10.1145/2663165.2663317
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all theoretical results of Ghandeharizadeh, Irani, Lam, and Yap (`arXiv:2411.01246`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

The formalization covers:

1. **Variable-size cost-aware caching** (`CachingModel.lean`), including an explicit bridge to `Cslib.DataStructure.Online.Problem` and `Cslib.DataStructure.Paging` (from `CslibFrontier`).
2. **Standard Cao–Irani (1997) GreedyDual-Size (GDS)** (`GDS.lean`), including Proposition 1, a self-contained potential-function proof of exact $k$-competitiveness under arbitrary minimum-priority tie-breaking, and a `Cslib.DataStructure.Online.DetStrategy` instantiation.
3. **Precision-$p$ binary rounding** (`Rounding.lean`), including all four Table 1 examples, the $(1 + 2^{-p+1})$ multiplicative approximation bound, and Proposition 2 (together with a sharper tight bound and explicit counterexamples outside the range $p \le \lceil \log_2(U+1)\rceil$).
4. **The CAMP multi-queue LRU data structure** (`CAMP.lean`), proving that the head of each LRU queue attains the minimum $H$-value in its queue, establishing an exact step-by-step bisimulation with LRU-tie-broken GDS on rounded costs, bounding the active queue count, proving non-head hit stability, and establishing Proposition 3 ($(1 + 2^{-p+1})k$-competitiveness).
5. **Evolving access patterns** (`EvolvingPatterns.lean`), formalizing the Section 3.1 guarantee that items from a prior trace are completely evicted once a disjoint subsequent workload requests maximum-rounded-ratio items of total size at least cache capacity.
6. **Formalization notes, counterexamples, and concrete witnesses** (`SourceNotes.lean`), documenting two transcription discrepancies in Algorithm 1 with compiling non-competitiveness disproofs, plus concrete intended-domain witnesses jointly exercising Propositions 1, 2, 3, and Section 3.1.

Empirical trace-driven simulations and Twemcache runtime benchmarks (Sections 3–4 of `arXiv:2411.01246`) are experimental evaluations outside formal theorem-proving scope.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_01246` and are exported through the root umbrella `Papers/arxiv_2411_01246.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_01246/Rounding.lean` | `bitLength`, `campRound`, Table 1 examples, `(1 + 2^(-p+1))` bound, Proposition 2, boundary counterexamples |
| `Papers/arxiv_2411_01246/CachingModel.lean` | `usedSize`, `ValidCache`, `ValidStep`, `ValidSchedule`, `scheduleCost`, `optCost`, `Cslib` online/paging bridge |
| `Papers/arxiv_2411_01246/GDS.lean` | `GdsState`, `GdsInv`, `MinSelector`, `lruMinSelector`, `gdsStep`, Proposition 1, $k$-competitiveness, `gdsDetStrategy` |
| `Papers/arxiv_2411_01246/CAMP.lean` | `CampState`, `CampInv`, `campStep`, LRU head-minimality, GDS bisimulation, heap bounds, Proposition 3 |
| `Papers/arxiv_2411_01246/EvolvingPatterns.lean` | Section 3.1 evolving access-pattern eviction guarantee |
| `Papers/arxiv_2411_01246/SourceNotes.lean` | Literal Algorithm 1 (`literalAlg1Step`), non-competitiveness disproofs, intended-domain joint witnesses |

## Main Results & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_01246` | Notes |
| :--- | :--- | :--- |
| Algorithm 1 (`main.tex:189-205`) | `gdsStep`, `gdsRun`, `literalAlg1Step`, `hitUpdateGdsStep` | Standard Cao–Irani GDS (`gdsStep`) used for competitiveness; see Formalization Note 1 |
| Proposition 1 (`main.tex:210-216`) | `gdsStep_level_mono`, `gdsStep_inv_and_valid`, `gdsRun_prop1`, `literalAlg1Run_prop1` | Proved for both standard GDS and literal Algorithm 1 |
| LRU queue head-minimality (`main.tex:319-331`) | `camp_queue_head_min_prio`, `camp_min_head_eq_lruMinSelector`, `campRun_inv_and_simulates_gds` | Head of each non-empty LRU queue minimizes `H` in its queue; min-bucket head equals global LRU-tie-broken minimum |
| Rounding scheme & Table 1 (`main.tex:399-427`) | `campRound`, `testBit_campRound`, `table1_example_1`, `table1_example_2`, `table1_example_3`, `table1_example_4` | Exact binary precision-$p$ rounding matching all 4 Table 1 entries |
| Proposition 2 (`main.tex:433-438`) | `distinct_rounded_values_le_nat`, `distinct_rounded_values_le_real`, `distinct_rounded_values_tight`, `camp_activeBuckets_card_le_prop2` | Requires `p ≤ ⌈log₂(U + 1)⌉`; see Formalization Note 2 |
| GDS $k$-competitiveness (`main.tex:169,444,477`) | `gds_competitive_general`, `gds_competitive`, `gds_competitive_opt`, `gdsDetStrategy_isCompetitiveFrom_empty` | Self-contained proof under standard Lean axioms via potential function |
| Rounding approximation (`main.tex:456-463`) | `campRound_approx`, `campRound_rel_error_le`, `roundedCost_approx` | `campRound p x ≤ x ≤ (1 + 2^(-p+1)) * campRound p x` for `p ≥ 1` |
| Proposition 3 (`main.tex:451-484`) | `campStates_eq_campStates_rounded`, `campCost_div_le_rounded`, `campCost_rounded_eq_gds`, `camp_competitive_general`, `camp_competitive_opt`, `camp_competitive` | Full $(1 + 2^{-p+1})k$-competitiveness (and unnormalized `C / s_min` generalization) |
| Heap size & non-head hit stability (`main.tex:541-550`) | `camp_activeBuckets_card_le_cache`, `camp_activeBuckets_card_le_prop2`, `camp_hit_nonHead_preserves_heads` | Non-empty queue count bounded by both cache cardinality and Proposition 2; non-head hits leave all queue heads unchanged |
| Evolving access patterns (`main.tex:793-795`) | `camp_evicts_old_trace_of_max_ratio_size_ge` | All old-trace items evicted once disjoint requests cover max-rounded-ratio items of total size `≥ C` |

## Upstream Libraries Reused

- `Cslib.DataStructure.Online.Problem`, `Cslib.DataStructure.Online.DetStrategy`, and `Cslib.DataStructure.Online.DetStrategy.IsCompetitiveFrom` (`CslibFrontier.DataStructure.Online.Basic`): instantiated by `weightedCachingProblem`, `gdsDetStrategy`, and `gdsDetStrategy_isCompetitiveFrom_empty`.
- `Cslib.DataStructure.Paging.ValidStep` and `Cslib.DataStructure.Paging.stepCost` (`CslibFrontier.DataStructure.Paging.Basic`): reconciled with `weightedCachingProblem` in the unit-size, unit-cost case (`weightedCachingProblem_validStep_of_paging`).

## Formalization Notes

### 1. Algorithm 1 pseudocode (`main.tex:189-205`, `arXiv:2411.01246`)

Algorithm 1 in `arXiv:2411.01246` summarizes GreedyDual-Size (GDS) from Cao and Irani (1997), which the paper cites for $k$-competitiveness (`main.tex:169,444,477`). Compared against standard Cao–Irani GDS, the literal pseudocode in Algorithm 1 has two transcription discrepancies:

1. **Eviction-loop order (lines 5–6, `main.tex:198-199`)**: Algorithm 1 evicts a minimum-$H$ item $q$ *before* executing $L \leftarrow \min_{q \in M} H(q)$ (leaving $L$ undefined if $M$ becomes empty, and otherwise setting $L$ to the *second*-smallest $H$-value rather than the evicted item's $H$-value).
2. **Inflation update on hits (line 2, `main.tex:195`)**: Algorithm 1 executes $L \leftarrow \min_{q \in M \setminus \{p\}} H(q)$ on every cache hit (undefined if $M = \{p\}$, and advancing $L$ without any eviction).

Proposition 1 (`main.tex:210-216`) continues to hold under literal Algorithm 1 (with the natural convention that $L$ is unchanged when the minimum is taken over an empty set); this is proved in `Papers.arxiv_2411_01246.literalAlg1Run_prop1`. However, both discrepancies independently break competitiveness for every constant factor $c$ and additive constant $b$, even with unit-size items, $k = 2$, exact power-of-two costs (fixed points of `campRound p` for every $p \ge 1$), arbitrary minimum-priority tie-breaking, and nonempty caches on every minimum:

- `Papers.arxiv_2411_01246.literalAlg1_not_competitive`: disproves $(c, b)$-competitiveness for literal Algorithm 1 (`literalAlg1Step`) on `Fin 3` with zero hits (`[0, 1, 2]` followed by $N$ repetitions of `[1, 0, 2]`).
- `Papers.arxiv_2411_01246.hitUpdateGds_not_competitive`: even after restoring the Cao–Irani eviction-loop order in lines 5–6, keeping the line 2 hit update (`hitUpdateGdsStep`) still fails to be $(c, b)$-competitive on `Fin 3` (`[0, 1]` followed by $N$ repetitions of `[1, 2, 2, 0, 2, 1, 1, 0]`).

Using standard Cao–Irani GDS (`gdsStep`: $L$ unchanged on hits; $L \leftarrow \min_{q \in M} H(q)$ recorded *before* evicting $q$ on misses) restores exact $k$-competitiveness (`gds_competitive_opt`), the multi-queue CAMP bisimulation (`campRun_inv_and_simulates_gds`), Proposition 3 (`camp_competitive`), and the Section 3.1 eviction guarantee (`camp_evicts_old_trace_of_max_ratio_size_ge`).

### 2. Precision range hypothesis in Proposition 2 (`main.tex:433-438`, `arXiv:2411.01246`)

Proposition 2 (`main.tex:433-438`) bounds the number of distinct precision-$p$ rounded values in $\{1, \dots, U\}$ by $(\lceil \log_2(U+1) \rceil - p + 1) 2^p$ without explicitly stating the hypothesis $p \le \lceil \log_2(U+1) \rceil$. When $p > \lceil \log_2(U+1) \rceil$, the formula becomes non-positive while the set of rounded values is nonempty:

- `Papers.arxiv_2411_01246.prop2_counterexample_U3_p3`: for $U = 3, p = 3$, there are $3$ distinct rounded values whereas $(\lceil \log_2(4) \rceil - 3 + 1) \cdot 2^3 = 0$.
- `Papers.arxiv_2411_01246.prop2_counterexample_U1_p4`: for $U = 1, p = 4$, there is $1$ distinct rounded value whereas $(\lceil \log_2(2) \rceil - 4 + 1) \cdot 2^4 = -32$.

Under the hypothesis $p \le \lceil \log_2(U+1) \rceil$ (equivalently `p ≤ Nat.clog 2 (U + 1)`), the stated bound holds (`distinct_rounded_values_le_nat`, `distinct_rounded_values_le_real`), as does the sharper tight upper bound `(2^p - 1) + (Nat.clog 2 (U + 1) - p) * 2^(p - 1)` (`distinct_rounded_values_tight`).

### 3. Normalization, scaling, and concrete witnesses

- **Cache capacity normalization**: Following standard GDS conventions, `camp_competitive` and `gds_competitive` normalize the minimum item size to $1$ so that $k = C / s_{\min} = C$. The unnormalized general theorems `gds_competitive_general`, `camp_competitive_general`, and `camp_competitive_opt` hold for arbitrary positive minimum item size $s_{\min} > 0$ with ratio $C / s_{\min}$ and $(1 + 2^{-p+1})(C / s_{\min})$ respectively.
- **Fixed-multiplier integer scaling**: Per `main.tex:504-507`, `CAMP.lean` parameterizes `campStep` and `roundedCost` by an arbitrary positive scaling factor `scale > 0` mapping integer-converted ratios back to real cost-to-size ratios.
- **Concrete joint witnesses**: `intended_domain_witness_prop1_prop2_prop3` instantiates Propositions 1, 2, and 3 simultaneously on a variable-size, variable-cost 5-item key-value store (`k = 10`, `p = 4`, `U = 500`, incorporating all four Table 1 ratios), and `intended_domain_witness_evolving_trace` instantiates the Section 3.1 evolving-pattern theorem on a variable-size 6-item instance.
