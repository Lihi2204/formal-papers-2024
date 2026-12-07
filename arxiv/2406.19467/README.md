# Resilient Functions: Optimized, Simplified, and Generalized (`arXiv:2406.19467`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete `sorry`-free Lean 4 (`v4.36.0`) formalization of *Resilient functions: Optimized,
simplified, and generalized* by Peter Ivanov and Emanuele Viola (`arXiv:2406.19467`), built on
`Mathlib`, `Cslib`, and `CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Resilient functions: Optimized, simplified, and generalized*
- **Author(s)**: Peter Ivanov, Emanuele Viola
- **Copyright**: Copyright © 2024 Peter Ivanov, Emanuele Viola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19467 (`arXiv:2406.19467v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2406_19467` and are re-exported from
`Papers.arxiv_2406_19467`. Compiled item numbering follows `AL_june26.tex`
(shared theorem counter up to `\end{document}` at line 1198).

| Source Item (`AL_june26.tex`) | Lean Declaration | Module |
| --- | --- | --- |
| Def. 1 (`def:influence`, L143) | `IsTradeoffResilient`, `IsUniformTradeoffResilient` | `Defs.lean` |
| Thm. 2 (`thm:resilient_balanced-main`, L160) | `thm_resilient_balanced_main`, `thm_resilient_balanced_main_rpow` | `MainResults.lean` |
| Def. 3 ($B_\sigma$, L189) | `bernoulliDist` | `Defs.lean` |
| Thm. 4 (`thm:resilient_explicit`, L194) | `thm_resilient_explicit`, `thm_resilient_explicit_rpow` | `ExplicitMain.lean` |
| Thm. 5 (`thm:match-kkl`, L279) | `thm_match_kkl_explicit`, `thm_match_kkl` | `MatchKKL.lean` |
| Defs. 6–7 ($C_G$, $p$, $\text{bias}$, L318–340) | `subCircuit`, `alCircuit`, `tribeZeroProb`, `targetBias` | `Defs.lean` |
| Fact 8 (`fact:bias_independent`, L348) | `fact_bias_independent_counterexample`, `fact_bias_independent_repaired` | `Defs.lean` |
| Def. 9 & Claim 10 (`def:sampler`, `claim:equivalent-definition`, L358–377) | `IsSampler`, `IsSamplerNonzero`, `IsSampler.to_isSamplerNonzero_of_two_le` | `Defs.lean` |
| Facts 11–12 (`thm:sampler-intro-1-1`, `fact:nonzero-to-zero`, L380–390) | `fact_identity_is_sampler`, `fact_nonzero_to_zero` | `Defs.lean` |
| Thm. 13 (`thm:sampler-walk`, [RR17], L401) | `expect_pow_sum_walkAt_le`, `thm_sampler_walk` | `ExpanderAndRS.lean` |
| Def. 14 & Fact 15 (`fact:rs-design`, L411–424) | `IsDesign`, `fact_rs_design_boundary_counterexample`, `fact_rs_design_repaired` | `Defs.lean`, `ExpanderAndRS.lean` |
| Lem. 16 & Props. 20–21 (`thm:explicit-sampler-design`, L438, L652–681) | `prop_G_is_sampler`, `prop_G_is_design`, `lem_explicit_sampler_design` | `ExplicitGenerator.lean` |
| Lem. 17 (`lem:resilience-1-1`, L452, L722) | `lem_resilience_nonzero`, `lem_resilience`, `lem_resilience_nonzero_of_prob` | `Resilience.lean` |
| Lem. 18 (`lem:sampler-to-bias-1`, L470, L783) | `lem_sampler_to_bias_core`, `lem_sampler_to_bias` | `SamplerToBias.lean` |
| Lem. 19 (`lem:exists-shifted-sampler-1`, L530) | `lem_exists_shifted_sampler` | `NonExplicitGenerator.lean` |
| Prop. 22 (`prop:cwise-sampler`, L686) | `prop_cwise_sampler` | `ExpanderAndRS.lean` |
| Props. 23–24 (`fact:bonferroni`, `lem:janson`, L792–823) | `prop_bonferroni`, `prop_janson_prod`, `prop_janson` | `JansonBonferroni.lean` |
| Lems. 25–26 & Props. 27–29 (L843–1047) | `lem_post_janson`, `lem_max_power_exact`, `prop_powers_to_sampler`, `prop_overlap_expect_le`, `prop_small_to_all` | `SamplerToBias.lean` |
| Lem. 31 (`prop:al-trick`, L1066) | `alBalancedCircuit`, `lem_al_trick` | `BalancingCircuit.lean` |

## Upstream Reuse

This formalization directly builds on canonical upstream types and theorems:

- `Cslib.Computability.Circuit` (`Circuit`, `Circuit.size`, `Circuit.depth`, `Circuit.depthWith`,
  `Circuit.eval`, `Circuit.comp`, `Circuit.append`, `Circuit.wiring`, `Circuit.oneGate`)
- `CslibFrontier.Computability.Circuit.Boolean.Unbounded` (`Unbounded.signature`, `Unbounded.Op`,
  `Unbounded.interpretation`, `Unbounded.andOrCost`) and `CslibFrontier.Computability.Circuit.Pi`
- `CslibFrontier.Probability.Resilience` (`coalitionInfluence`, `IsUndetermined`) and
  `CslibFrontier.Foundations.BooleanAnalysis.Bernoulli` (`bernoulliWeight`, `bernoulliAverage`)
- `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.BoundedDifferences`,
  `CslibFrontier.Foundations.Combinatorics.Expander.{Walk,Hitting,Arithmetic}` (explicit constant-degree
  arithmetic expander `arithmeticExpander` on prime vertex sets)

## Formalization Notes

During formalization of `AL_june26.tex` (`arXiv:2406.19467`), two auxiliary technical facts were
found to require sharpened bounds or boundary hypotheses when stated with universal quantifiers,
and both are resolved with compiling counterexamples and sharp repairs that preserve all downstream
theorems:

1. **Fact 8 (`fact:bias_independent`, `AL_june26.tex:348-352`, `arXiv:2406.19467`)**:
   The stated upper bound $|\mathrm{bias}(u,v,w,\sigma) - 1/2| \le c\,\sigma^w$ for a universal
   constant $c > 0$ does not hold uniformly as $\ln(u / \ln 2)$ grows independently of $\sigma^{-w}$:
   because $v \approx \sigma^{-w}\ln(u / \ln 2)$, the second-order expansion
   $(1 - \sigma^w)^v \approx \exp(-v\sigma^w - \tfrac{1}{2}v\sigma^{2w})$ incurs a relative error
   of order $v\sigma^{2w} = \sigma^w \ln(u/\ln 2)$ rather than $\sigma^w$. We prove that for every
   $c > 0$ there exist valid parameters violating the unscaled bound
   (`Papers.arxiv_2406_19467.fact_bias_independent_counterexample`), and prove the sharp repair
   $|\mathrm{bias}(u,v,w,\sigma) - 1/2| \le 3\,\sigma^w(\ln(u/\ln 2) + 1)$
   (`Papers.arxiv_2406_19467.fact_bias_independent_repaired`), as well as the direct alignment
   estimate used in Theorems 2 and 4.

2. **Fact 15 (`fact:rs-design`, `AL_june26.tex:420-424`, `arXiv:2406.19467`)**:
   The statement allows the boundary case $w = v$ for a degree-$\ell$ Reed–Solomon code
   $\mathrm{RS} : [v]^\ell \to [v]^w$ evaluated on $\mathbb{F}_v$ and asserts both $\ell$-wise
   independence and the $(w-\ell)$-design property under cyclic row shifts. At the boundary
   $v = 2, \ell = 1, w = 2$, no map $G : [2]^1 \to [2]^2$ can simultaneously be $1$-wise uniform
   and a $1$-design (`Papers.arxiv_2406_19467.fact_rs_design_boundary_counterexample`), because
   constant shifts collapse constant codewords and evaluation at $0 \in \mathbb{F}_v$ leaves the
   constant term invariant. For the strict interior $\ell \le w < v$, evaluating degree-$\ell$
   polynomials with zero constant term on the nonzero points $\mathbb{F}_v^\times$ simultaneously
   achieves $\ell$-wise uniformity and the $(w-\ell)$-design property
   (`Papers.arxiv_2406_19467.fact_rs_design_repaired`), which suffices for all downstream
   applications in Lemma 16 and Theorem 4.
