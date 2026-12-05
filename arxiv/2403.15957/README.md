# Putting all eggs in one basket: some insights from a correlation inequality (`arXiv:2403.15957`)

## Source & Attribution

- **Title**: *Putting all eggs in one basket: some insights from a correlation inequality*
- **Author(s)**: Pradeep Dubey, Siddhartha Sahi, Guanyang Wang
- **Copyright**: Copyright © 2024 Pradeep Dubey, Siddhartha Sahi, Guanyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15957 (`arXiv:2403.15957`, `SOURCE_LICENSE.txt` dated `2024-03-23`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, propositions, lemmas, corollaries, proofs, and analytical remarks in `main.tex` (`arXiv:2403.15957`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Correlation inequality core** (`PaperLib.Probability.Percolation.PartialCoupling`): partial-coupling probability measure $\mu_S$ on $\mathcal{P}(H) \times \mathcal{P}(H)$, convolution $(f \star g)(S)$, singleton algebraic identity (`Lemma \ref{lem-key}`), monotonicity of $f \star g$ for monotone set functions (`Theorem \ref{th:main}`), Harris's inequality (`Corollary \ref{AH}`), and product-expectation monotonicity under partition coarsening (`Corollary \ref{Corollary}`).
- **Binary risk-concentration applications** (`Papers/arxiv_2403_15957/Applications.lean`):
  - **Example 1** (Section 2): two-input Cobb–Douglas stochastic production, single-supplier comparison $p_1^2 \le p_1$, monotonicity of $\Pi_1(S)$, and grand-coalition optimality (`Proposition \ref{Production Claim}`).
  - **Example 2** (Section 3): military tactics for disabling two communication networks $(H_R, \mathcal{C}_R)$ and $(H_B, \mathcal{C}_B)$, monotonicity of disabling both (`Proposition \ref{Military Claim}`) and neither (`Proposition \ref{Military Claim 2}`), anti-monotonicity of disabling exactly one, espionage robustness, and weapon-cost comparison when $H_R, H_B$ are known.
  - **Example 3** (Section 3 / Section 4 of paper): corporate merger simple voting games $f_A, f_B$, merger probability monotonicity (`Proposition \ref{Merger Claim}`), and weighted voting game realization (`Footnote 2`).
- **Multi-commodity production & shipping-partition game** (`Papers/arxiv_2403_15957/MultiCommodityGame.lean`):
  - **Example 4** (Section 4): multi-input stochastic production with shipping partitions $\mathbf{P} = (P^h)_{h \in H}$, monotonicity under componentwise coarsening (`Proposition \ref{production claim 2}`), and multi-input Cobb–Douglas specialization.
  - **Strategic game & proofs** (Sections 5 & 6.5–6.7): two-part merge identity and inequality (`Proposition \ref{Key Proposition}`), coarsening induction, and dominant strategy property of the single-block partition (`Proposition \ref{thm: dominant}`).
  - **Remarks** (Section 7): robust optimality (`Remark \ref{robust optimality}`), subadditive shipping costs (`Remark \ref{costs}`), strict dominance and unique pure-strategy Nash equilibrium under interior arrival probabilities $p_h \in (0, 1)$ and strictly positive strictly increasing factor functions $F_k^h > 0$ (`Remark \ref{NE and dominance}`), *ex post* optimality conditional on other players' realizations (`Remark \ref{ex post optimality}`), and incentive compatibility via profit sharing (`Remark \ref{incentive compatibility}`).

## Section-to-Module Mapping

| Paper Section / Label | Lean Module | Key Declarations |
| --- | --- | --- |
| §6, `Definition`, `Lemma \ref{lem-key}` | `PaperLib.Probability.Percolation.PartialCoupling` | `partialCouplingMeasure`, `partialCouplingConv`, `partialCouplingConv_singleton_sub_empty` |
| §6, `Theorem \ref{th:main}`, `Corollary \ref{AH}`, `Corollary \ref{Corollary}` | `PaperLib.Probability.Percolation.PartialCoupling` | `partialCouplingConv_monotone`, `finsetBernoulliExpect_mul_ge_of_monotone`, `prod_finsetBernoulliExpect_mono_finpartition` |
| §2, , `Proposition \ref{Production Claim}`, §6.2 | `Papers/arxiv_2403_15957/Applications.lean` | `cobbDouglasOutput`, `cobbDouglasExpectedOutput`, `cobbDouglasExpectedOutput_unique`, `cobbDouglasExpectedOutput_monotone`, `cobbDouglasExpectedOutput_le_univ` |
| §3, `Proposition \ref{Military Claim}`, `Proposition \ref{Military Claim 2}`, §6.3, Remark | `Papers/arxiv_2403_15957/Applications.lean` | `militaryBothProb`, `militaryNeitherProb`, `militaryExactlyOneProb`, `militaryBothProb_monotone`, `militaryBothProb_le_univ_robust`, `militaryNeitherProb_monotone`, `militaryExactlyOneProb_antitone`, `militaryWeaponCost_le_of_targeted` |
| §3 (Corporate merger), `Proposition \ref{Merger Claim}`, §6.4, Footnote 2 | `Papers/arxiv_2403_15957/Applications.lean` | `IsSimpleVotingGame`, `mergerProb`, `mergerProb_monotone`, `mergerProb_le_univ`, `weightedVotingGame`, `isSimpleVotingGame_weightedVotingGame` |
| §4, `Proposition \ref{production claim 2}`, §6.7, Cobb–Douglas Remark | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `multiCommodityExpectedOutput`, `multiCommodityExpectedOutput_monotone`, `multiCommodityExpectedOutput_le_top`, `multiCommodityCobbDouglas`, `multiCommodityCobbDouglas_monotone` |
| §5, `Proposition \ref{Key Proposition}`, §6.5 | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `exPostExpectedPayoff`, `exPostExpectedPayoff_mergeParts_sub`, `keyProposition_exPost`, `keyProposition_exPost_strict` |
| §5, `Proposition \ref{thm: dominant}`, §6.6 | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `playerExpectedPayoff`, `playerExpectedPayoff_update_monotone`, `top_isDominantStrategy` |
| §7.1–7.2, `Remark \ref{robust optimality}`, `Remark \ref{costs}` | `Papers/arxiv_2403_15957/Applications.lean`, `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `binaryStrategyCost_antitone`, `cobbDouglasNetPayoff_monotone`, `totalShipmentCost`, `totalShipmentCost_antitone` |
| §7.3, `Remark \ref{NE and dominance}` | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `IsDominantStrategy`, `IsStrictlyDominantStrategy`, `top_isStrictlyDominantStrategy`, `coarseProfile_unique_isNashEquilibrium` |
| §7.4, `Remark \ref{ex post optimality}` | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `playerExpectedPayoff_eq_expect_exPost`, `exPostExpectedPayoff_monotone`, `exPostExpectedPayoff_le_top` |
| §7.5, `Remark \ref{incentive compatibility}` | `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `incentiveCompatible_profitShare_dominant` |
| Nontrivial `Fin 2` witnesses | `Papers/arxiv_2403_15957/Applications.lean`, `Papers/arxiv_2403_15957/MultiCommodityGame.lean` | `exists_nontrivial_cobbDouglas_strict`, `exists_nontrivial_military_strict`, `exists_nontrivial_weightedMerger_strict`, `exists_nontrivial_multiCommodity_strict`, `exists_nontrivial_shippingGame_unique_ne` |
