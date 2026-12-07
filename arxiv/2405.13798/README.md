# Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in Generative Language Models (`arXiv:2405.13798v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, constructions, and
proof arguments from *Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for
Perplexity in Generative Language Models* (`arXiv:2405.13798v4`).

## Formalization Notes

Statement discrepancies and formalization repairs recorded against the compiled source of:

> Tyler Bell, Avinash Mudireddy, Ivan Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai,
> *Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in
> Generative Language Models*, `arXiv:2405.13798v4` (the source archive).

All counterexamples below compile on genuine `SequentialModel` carriers under all standing
assumptions of the paper in [`Papers/arxiv_2405_13798/Counterexamples.lean`](Papers/arxiv_2405_13798/Counterexamples.lean).

### 1. Missing Threshold Restriction $\varepsilon < \Delta g$ in Proposition 4.2 (`typical_sets.tex:55-64`)

- **Source location**: `typical_sets.tex`, lines 55–64
  (Assumption 4.1, Equation (24), and Proposition 4.2).
- **Note**: In `typical_sets.tex:47`, the purged typical set
  $\mathcal{P}_{M,G}^n(\varepsilon)$ is parametrized by an arbitrary $\varepsilon > 0$.
  Assumption 4.1 (`typical_sets.tex:55-60`) introduces an entropy gap $\Delta g > 0$ and
  $\rho > 0$ such that at least a fraction $\rho$ of $\mathcal{P}_{M,G}^n(\varepsilon)$ satisfies
  $h_M(\mathbf{Y}_n) \le g(n) - \Delta g$. Proposition 4.2 (`typical_sets.tex:62-64`)
  then claims that $|\mathcal{P}_{M,G}^n(\varepsilon)| / |\mathcal{G}(n)|$ decays exponentially
  for the parameter $\varepsilon$ of $\mathcal{P}_{M,G}^n(\varepsilon)$, without constraining
  $\varepsilon < \Delta g$. However, the proof (`typical_sets.tex:67`) switches the typicality
  tolerance on the fly to $\Delta g / 2$, bounding $l_M(\mathbf{Y}_n) \le g(n) - \Delta g / 2$ for
  $\mathbf{Y}_n \in \mathcal{E}_2(n)$; for $\mathbf{Y}_n \in \mathcal{P}_{M,G}^n(\varepsilon)$,
  one actually only has $l_M(\mathbf{Y}_n) < h_M(\mathbf{Y}_n) + \varepsilon \le g(n) - (\Delta g - \varepsilon)$,
  which requires $\varepsilon < \Delta g$ to give an exponentially decaying upper bound.
- **Counterexample (`prop_typical_counterexample_large_eps`)**: In
  `Papers/arxiv_2405_13798/Counterexamples.lean`, `largeEpsModel : SequentialModel (Fin 4)` with
  binary grammatical dictionary `binDict n` (`|(binDict n)| = 2^n`, `grammaticalRate = 1 >= 1`,
  `grammaticalProb = 1/2 > 0`) satisfies `HasEntropyGap largeEpsModel binDict 10 (1/5) (1/2)`
  for all $n \ge 10$ (at the exact gap $\Delta g = 1/5$ and fraction $\rho = 1/2$), while for
  $\varepsilon = 10 > \Delta g$,
  $|\mathcal{P}_{M,G}^n(10)| \ge \tfrac{1}{2} |\mathcal{G}(n)|$ for every $n \ge 10$, so the ratio
  does not vanish and violates any bound $2^{-\gamma n}$ with $\gamma > 0$.
- **Formalization**: Require $\varepsilon < \Delta g$ (or specialize to $\varepsilon \le \Delta g / 2$).
  Under $0 < \varepsilon < \Delta g$, `prop_typical_bound` proves
  $|\mathcal{P}_{M,G}^n(\varepsilon)| \le \rho^{-1} |\mathcal{G}(n)| 2^{-n(\Delta g - \varepsilon)}$
  and `prop_typical` establishes exponential decay at rate $(\Delta g - \varepsilon) / 2 > 0$
  ([`Papers/arxiv_2405_13798/TypicalSets.lean`](Papers/arxiv_2405_13798/TypicalSets.lean)).

### 2. Sign discrepancy in the $-\log_2(\rho)/n$ Term of Proposition 4.2 (`typical_sets.tex:72`)

- **Source location**: `typical_sets.tex`, lines 70–72.
- **Note**: Line 70 establishes the valid intermediate inequality
  $$1 \ge \frac{\rho\, |\mathcal{P}_{M,G}^n(\varepsilon)|}{|\mathcal{G}(n)|}\, 2^{n \Delta g / 2},$$
  from which dividing by $\rho \in (0, 1]$ yields a factor
  $\rho^{-1} = 2^{-\log_2 \rho} \ge 1$, i.e.,
  $$|\mathcal{P}_{M,G}^n(\varepsilon)| \le |\mathcal{G}(n)|\, 2^{-n \left(\frac{\Delta g}{2} + \frac{\log_2(\rho)}{n}\right)}.$$
  Line 72 prints the opposite sign in the exponent:
  $|\mathcal{P}_{M,G}^n(\varepsilon)| \le |\mathcal{G}(n)|\, 2^{-n \left(\frac{\Delta g}{2} - \frac{\log_2(\rho)}{n}\right)}$.
  Because $0 < \rho \le 1$ gives $\log_2(\rho) \le 0$, the printed exponent equals
  $-n \Delta g / 2 + \log_2(\rho) = \log_2(\rho) - n \Delta g / 2$, multiplying the bound by
  $\rho \le 1$ instead of $\rho^{-1} \ge 1$.
- **Counterexample (`prop_typical_sign_erratum_counterexample`)**: In
  `Papers/arxiv_2405_13798/Counterexamples.lean`, `SequentialModel.iid errSignPMF` on `Fin 4`
  (with weights $(1/2, 1/2, 0, 0)$) and full dictionary `𝒢 n = Finset.univ` (`g(n) = 2`,
  `p_G(n) = 1`) satisfy `HasEntropyGap M 𝒢 (1/2) 1 (1/16)` with $0 < \varepsilon = 1/2 \le \Delta g / 2$,
  yet for every $1 \le n \le 6$,
  $$|\mathcal{P}_{M,G}^n(\varepsilon)| = 2^n > 4^n \cdot 2^{-n(\frac{\Delta g}{2} - \frac{\log_2 \rho}{n})} = 2^{3n/2 - 4}.$$
- **Formalization**: `prop_typical_bound_logb` and `prop_typical_half` in
  [`Papers/arxiv_2405_13798/TypicalSets.lean`](Papers/arxiv_2405_13798/TypicalSets.lean) establish the corrected signs
  $2^{-n((\Delta g - \varepsilon) + \log_2(\rho)/n)}$ and
  $2^{-n(\Delta g / 2 + \log_2(\rho)/n)}$ respectively.

### 3. Formalization Notes on Standard Mathematical Conventions

The following standard conventions were made explicit during formalization (not differences from the source text):

- **Positive-probability guard for logarithms**: In `logb_perplexity`, `TypicalSets`, and
  `UnEquipartition`, strings with zero prefix probability are excluded (almost surely empty by
  `SequentialModel.ae_forall_prefixPMF_ne_zero` and `ae_forall_prefixPMF_iid_ne_zero`), and
  cross-entropy bounds assume support inclusion `p.support ⊆ q.support` matching finite
  cross-entropy.
- **Positive-length indexing ($n \ge 1$) for grammatical dictionaries**: Matching `typical_sets.tex:13,98-119`,
  `prop_purge`, `tendsto_condProb_purgedTypicalSet`, `grammarPolice_tendsto_purgedTypicalSet`,
  `grammarPolice_constriction`, `grammarPolice_constriction_of_rate`, and
  `grammarPolice_constriction_of_language` assume `pG ≤ M.grammaticalProb (𝒢 n)` for `1 ≤ n`
  (so decidable formal languages `L` need not contain the empty string `[]`).
- **Unconditional vs. bounded-surprisal AEP (`prop_newaep`)**: Because the token dictionary
  $\mathcal{Y}$ is finite, the conditional variances $\lambda^2(p_n)$ are uniformly bounded by
  $|\mathcal{Y}| \cdot 4 / (e \ln 2)^2$ even without a uniform positive lower bound on nonzero
  token probabilities (`logDev_sq_le_uniform`). Both the unconditional proof (`prop_newaep`) and
  the paper's bounded-surprisal pathway (`prop_newaep_of_pos_lower_bound`) are formalized.
- **Independent-model Chebyshev bound (Equation (17))**: `auxIndependent_chebyshev` states
  the inequality for the auxiliary independent model $M'_{\mathbf{s}}$ (`theory.tex:185`), while
  `exists_dependent_chebyshev_violation` (`Counterexamples.lean`) confirms that the naive
  dependent analogue with random denominator $\lambda_M(\mathbf{Y}_N)$ fails in general
  (`theory.tex:147`).

## Source & Attribution

- **Title**: *Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in Generative Language Models*
- **Author(s)**: Tyler Bell, Avinash Mudireddy, Ivan Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai
- **Copyright**: Copyright © 2025 Tyler Bell, Avinash Mudireddy, Ivan Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13798 (`arXiv:2405.13798v4`); arXiv cs.CL (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled mathematical results from `arXiv:2405.13798v4` (Sections 1–4, the
threshold guarantee of Section 6, and Appendix A) are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
Section 5 (*Experiments with Open-Source Models*) consists of empirical evaluations on GPT-2 and
Llama 3.1 8B and is outside the scope of deductive proof, while the two statement discrepancies
in Section 4 (`typical_sets.tex:55-64` and `typical_sets.tex:72`) are repaired with compiling
counterexamples in `## Formalization Notes`.

## Canonical Upstream Carriers

- `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Basic`)
- `InformationTheory.pmfEntropyBase` (`PaperLib.InformationTheory.Entropy.SourceCoding`)
- `InformationTheory.pmfCrossEntropy`, `PMF.fiberCond` (`PaperLib.InformationTheory.Entropy.Shannon`)
- `InformationTheory.varentropy` (`PaperLib.InformationTheory.Entropy.Varentropy`)
- `TauCeti.Probability.empiricalMeasureOfFintype` (`TauCeti.Probability.Process.EmpiricalMeasure`)
- `MeasureTheory.Filtration`, `ProbabilityTheory.Kernel.trajMeasure`, `MeasureTheory.IsStoppingTime` (`Mathlib.Probability.*`)
- `MeasureTheory.IsMartingaleDifference`, `martingaleSum` (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`)
- `ProbabilityTheory.condVar` (`Mathlib.Probability.CondVar`)
- `ProbabilityTheory.geometricMeasure` (`Mathlib.Probability.Distributions.Geometric`)
- `TauCeti.meas_ge_le_integral_norm_sq_div_sq`, `TauCeti.meas_gt_le_div_sq_of_integral_sq_le` (`TauCeti.Probability.Moments.Chebyshev`)
- `MeasureTheory.TendstoInMeasure`, `ProbabilityTheory.strong_law_ae_real` (`Mathlib.*`)
- `Language` (`Mathlib.Computability.Language`)

## Module Map

| Module | Source Coverage | Key Formalized Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2405_13798/Defs.lean) | `theory.tex` §§2–3 (Equations (2)–(3), Definition 3.1, Equations (12)–(13), Equation (18)) | `crossEntropyBase2`, `logDev`, `logDev_sq_eq_varentropy_div`, `SequentialModel`, `prefixPMF`, `bayes_factorization`, `seqMeasure`, `perplexity`, `logPerplexity`, `empiricalEntropy`, `stringLogDev`, `typicalSet`, `auxIndependent` |
| [GenWLLN.lean](Papers/arxiv_2405_13798/GenWLLN.lean) | Appendix A (`gen_wlln.tex`: conditional means/variances, Lemmas A.1–A.2, Proposition A.1) | `tokenFiltration`, `seqProcess`, `partialSum`, `condMean`, `condVarSeq`, `condExp_seqProcess_ae_eq`, `condVar_seqProcess_ae_eq`, `isMartingaleDifference_seqProcess_sub_condMean`, `variance_partialSum_sub_condMeanSum`, `tendsto_prob_partialSum_sub_condMeanSum_of_bdd`, `tendsto_prob_partialSum_of_bdd` |
| [ToyAndCrossAEP.lean](Papers/arxiv_2405_13798/ToyAndCrossAEP.lean) | `theory.tex` §2 & Equation (11) (Propositions 2.1–2.2, Equations (5)–(6), Equation (8)) | `bayes_factorization_infinite`, `tokenCount`, `empiricalPMF`, `toMeasure_empiricalPMF_eq_empiricalMeasureOfFintype`, `prop_classical_aep1`, `cross_aep_limit_le`, `expect_logPerplexity_eq_expect_empiricalEntropy`, `prop_classical_aep2` |
| [UnEquipartition.lean](Papers/arxiv_2405_13798/UnEquipartition.lean) | `theory.tex` §3 (Proposition 3.1, §§3.1–3.2, Figure 1, Equation (17)) & Section 6 ($\alpha = 3$ threshold guarantee) | `surprisalPrefixFn`, `SequentialModel.stringLogDev_tendsto_zero`, `prop_newaep`, `prop_newaep_of_pos_lower_bound`, `tendsto_prob_mem_typicalSet`, `auxIndependent_chebyshev`, `auxIndependent_chebyshev_three`, `auxIndependent_aep` |
| [TypicalSets.lean](Papers/arxiv_2405_13798/TypicalSets.lean) | `typical_sets.tex` §§4.1–4.2 (Equations (19)–(26), Proposition 4.1, Assumption 4.1, Propositions 4.2–4.3) | `grammaticalRate`, `augTypicalSet`, `condGrammaticalPMF`, `inv_mul_entropy_condGrammaticalPMF_eq`, `purgedTypicalSet`, `prop_purge`, `tendsto_condProb_purgedTypicalSet`, `HasEntropyGap`, `prop_typical_bound`, `prop_typical`, `overTypicalSet`, `prop_overtypical`, `undertypical_fraction_tendsto_one` |
| [GrammarPolice.lean](Papers/arxiv_2405_13798/GrammarPolice.lean) | `typical_sets.tex` §4.3 (Constriction by Staying True to Type, Figure 2, Ex 1–3) | `grammarHittingTime`, `isStoppingTime_grammarHittingTime`, `seqMeasure_iid_map_grammarHittingTimeNat_eq_geometricMeasure`, `grammarPoliceOutput_law_eq_condGrammaticalPMF`, `grammarPolice_constriction`, `languageGrammaticalSet`, `witness_joint_nonvacuity` |
| [Counterexamples.lean](Papers/arxiv_2405_13798/Counterexamples.lean) | `theory.tex:147`, `llm_experiment.tex:121`, `typical_sets.tex:55-64,72` | `exists_dependent_chebyshev_violation`, `prop_newaep_non_converse`, `prop_typical_counterexample_large_eps`, `prop_typical_sign_erratum_counterexample` |
