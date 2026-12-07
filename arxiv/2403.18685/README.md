# Formalization of `arXiv:2403.18685v1`: Sample Representativeness in Multivariate Symmetrical Uncertainty for Feature Selection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Master's thesis by Gustavo Daniel Sosa Cabrera (*Representatividad Muestral en la Incertidumbre Simétrica Multivariada para la Selección de Atributos*, PEC / Universidad Nacional de Asunción, 2017; `arXiv:2403.18685v1`, Spanish original). Every declaration is formalized in idiomatic English inside `namespace Papers.arxiv_2403_18685` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *Representatividad Muestral en la Incertidumbre Sim\'etrica Multivariada para la Selecci\'on de Atributos*
- **Author(s)**: Gustavo Sosa-Cabrera
- **Copyright**: Copyright © 2024 Gustavo Sosa-Cabrera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18685 (`arXiv:2403.18685v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem and counterexample in `Papers.arxiv_2403_18685` uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers reused**: `InformationTheory.shannonEntropyRVReal` / `shannonEntropyReal` / `PMF.uniformFintype` (`PaperLib.InformationTheory.Entropy.Shannon`), `InformationTheory.condEntropyRVReal` / `condMutualInfoRVReal` (`PaperLib.InformationTheory.Entropy.Conditional`), `InformationTheory.mutualInfoRV` / `multiInfo` / `uniformBoolMeasure` (`PaperLib.InformationTheory.KullbackLeibler.MutualInformation`), `InformationTheory.binEntropyBase2` (`PaperLib.InformationTheory.DeletionChannel.Capacity`), `ProbabilityTheory.CondIndepFun` (`Mathlib.Probability.Independence.Conditional`), `ProbabilityTheory.estimatorBias` (`PaperLib.Probability.MonteCarlo.Multilevel.Basic`), `ProbabilityTheory.uniformStdSimplex` (`PaperLib.Statistics.Resampling.Bootstrap`), `TauCeti.Probability.multinomialMeasure` (`TauCeti.Probability.Distributions.Multinomial.*`), `TauCeti.Probability.chiSquaredMeasure` (`TauCeti.Probability.Distributions.ChiSquared.*`), `ProbabilityTheory.chiSquaredRejectSet` / `chiSquaredAcceptSet` (`PaperLib.Statistics.Asymptotic.SalicruTest`), `TauCeti.Probability.empiricalMeasureOfFintype` (`TauCeti.Probability.Process.EmpiricalMeasure`), and `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`).
- **Source discrepancies & minor notation notes**: Two literal statement discrepancies in `Capitulo02.tex` (the $IG$ identity-of-indiscernibles claim at lines 152–157 and the Markov blanket conditioning formula  at lines 268–273) are refuted by explicit counterexamples and proved in repaired form in [Formalization Notes](#formalization-notes). Minor typographic items in the Spanish text—writing $F_i$ for $A_i$ in `def:relevancia:debil` (`Capitulo02.tex:250`), $\log(X)$ for $\log_2|X|$ (`Capitulo02.tex:92`), the two-decimal rounded `MSU = 0.10` / `0.18` labels in `Tabla 3.1` (`Capitulo03.tex:163,179`, exact values $\approx 0.103793$ and $\approx 0.178662$), and the odd-parity / one-hot wording in `Capitulo04.tex:87`—are handled cleanly in the corresponding Lean definitions and bounds.
- **Experimental plots vs. formal proofs**: Chapters 1 and 5 are prose introduction/conclusions, and Chapters 3–4 report Monte Carlo simulation curves generated in R (`1.pdf`–`16.pdf`, `chi2_versus.pdf`). All compiled definitions, theorems, corollaries, `Lema*`, and the analytical mathematical mechanisms underlying the experiments (`Tabla 3.1`, `Tabla 3.2`, Kononenko's method, noisy $n$-bit XOR, finite-sample $MSU$ upward bias, and the $10|C|\prod_i |f_i|$ vs $\chi^2$ comparison at $k \in \{8, 12, 15, 18\}$) are formalized and proved in Lean 4.

## Module & Source Correspondence

| Module | Compiled Source Coverage (`arXiv:2403.18685v1`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [InformationMeasures.lean](Papers/arxiv_2403_18685/InformationMeasures.lean) | Ch. 2 §2.1 (`Capitulo02.tex:55–202`): Defs 1–7 (*Definición* 1–7), Entropy Props 1–5, *Teorema* `def:regla_cadena`, *Corolario* 2.2, *Teorema* 2.3–2.4, $IG$ Props 1–6, $IG$ semi-metric erratum, $SU$, $C$, $MSU$ | `entropyBase`, `entropyBits`, `jointEntropyBits`, `condEntropyBits`, `entropyBits_pi_fin`, `infoGainBits`, `condInfoGainBits`, `infoGainBits_pi_fin_chain_rule`, `not_infoGainBits_eq_zero_iff_eq`, `variationOfInfoBits`, `variationOfInfoBits_triangle`, `symUncertainty`, `symUncertainty_mem_Icc`, `totalCorrelationBits`, `multivariateSymUncertainty`, `multivariateSymUncertainty_mem_Icc`, `multivariateSymUncertainty_eq_zero_iff_iIndepFun`, `multivariateSymUncertainty_eq_one_iff`, `multivariateSymUncertainty_affine_invariance` |
| [FeatureRelevance.lean](Papers/arxiv_2403_18685/FeatureRelevance.lean) | Ch. 2 §2.2 (`Capitulo02.tex:203–284`): *Definición* `def:relevancia:fuerte`, `def:relevancia:debil`, `def:irrelevancia`, `def:manta:Markov`, `def:redundancia` | `CondProbEq`, `condProbEq_iff_condIndepFun`, `condProbEq_iff_condInfoGainBits_eq_zero`, `IsStronglyRelevant`, `IsWeaklyRelevant`, `IsIrrelevant`, `relevance_trichotomy`, `IsLiteralMarkovBlanket`, `not_isLiteralMarkovBlanket_of_indepFairCoins`, `IsMarkovBlanket`, `isMarkovBlanket_iff_withoutClass_of_condProbEq_full`, `IsRedundantIn`, `condProbEq_of_isRedundantIn`, `isRedundantIn_infoGainBits_eq`, `exists_joint_featureRelevance_witness` |
| [SampleRepresentativeness.lean](Papers/arxiv_2403_18685/SampleRepresentativeness.lean) | Ch. 3 §3.4.4 (`Capitulo03.tex:281–363`): Total representativeness, extreme samples, *Tabla 3.2* (`tab:chisq`), *Lema* (`\begin{lema*}`), multinomial sketch, `fig:test_chi` | `IsTotallyRepresentative`, `IsExtremeSample`, `pearsonChiSquared`, `chiSquaredCriticalValue`, `pearsonChiSquared_ge_of_apply_eq_zero`, `pearsonChiSquared_uniform_ge_div_card_sub_one`, `exists_isExtremeSample_pearsonChiSquared_uniform_eq`, `exists_threshold_chiSquared_gt_critical_of_isExtremeSample`, `exists_threshold_mem_chiSquaredRejectSet_of_isExtremeSample`, `strictAnti_multinomialMeasure_count_eq_zero`, `tendsto_multinomialMeasure_count_eq_zero`, `antitone_multinomialMeasure_isExtremeSample`, `exists_sample_size_prob_totallyRepresentative_ge`, `table32Observed`, `pearsonChiSquared_table32Observed`, `exists_smaller_extreme_slope_of_ne_uniform` |
| [EvaluationBias.lean](Papers/arxiv_2403_18685/EvaluationBias.lean) | Ch. 2 §§2.3–2.4 (`card_uni`, `card_multi`, `def_sesgo`), Ch. 3 §§3.2–3.4.3 (*Método de Kononenko*, XOR, *Tabla 3.1*, $10|C|\prod|f_i|$), Ch. 4 | `univariateCardinality`, `multivariateCardinality`, `multivariateCardinality_fin2_fin4_eq_fin4_bool`, `attrEvalBias`, `empiricalMSU`, `attrEvalBias_empiricalMSU_uniformBool_pos`, `table31a`, `table31b`, `table31c`, `empiricalMSU_table31a_eq_zero`, `empiricalMSU_table31b_mem_Ioo`, `empiricalMSU_table31c_mem_Ioo`, `empiricalMSU_table31_strictOrder`, `kononenkoAttrPMF`, `infoGainBits_kononenkoAttrPMF_eq`, `infoGainBits_kononenkoHalfPMF_pos`, `symUncertainty_kononenkoAttrPMF_strictAnti`, `noisyXorPMF`, `symUncertainty_coord_snd_noisyXorPMF`, `multivariateSymUncertainty_noisyXorPMF`, `tendsto_multivariateSymUncertainty_noisyXorWithNoise`, `proposedSampleSize`, `chi2_benchmarks_uniform_extremeSample_lower_bounds`, `chi2_benchmarks_mem_chiSquaredRejectSet` |

## Verification

Scoped build, linter, module-system, and axiom checks on the umbrella target:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_18685'
lake exe axioms --module 'Papers.arxiv_2403_18685'
```

## Formalization Notes

This note documents two literal statement discrepancies found in `Capitulo02.tex` (`arXiv:2403.18685v1`, Spanish original by Gustavo Daniel Sosa Cabrera), together with their formal counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp repairs in `Papers/arxiv_2403_18685/`.

---

### 1. Information Gain Identity of Indiscernibles (`Capitulo02.tex:152–157`)

- **Source statement** (`Capitulo02.tex:152–157`, `arXiv:2403.18685v1`, Section 2.1.2):
  After defining information gain $IG(X; Y) = H(X) - H(X \mid Y)$, the text states that $IG$ is a semi-metric (citing Kraskov et al., 2003) satisfying:
  1. $IG(X; Y) \ge 0$ (nonnegativity),
  2. $IG(X; Y) = 0 \iff X = Y$ (*identidad de los indiscernibles*),
  3. $IG(X; Y) = IG(Y; X)$ (symmetry).
- **Discrepancy**:
  Both implications of item 2 fail for general discrete random variables:
  - For any non-constant discrete random variable $X$, $IG(X; X) = H(X) > 0 \ne 0$, so $X = Y$ does not imply $IG(X; Y) = 0$.
  - Conversely, for two distinct independent random variables $X \ne Y$, $IG(X; Y) = 0$ holds even though $X \ne Y$.
  (In Kraskov et al., 2003, the metric/semi-metric quantity is the variation of information $D(X, Y) = H(X, Y) - I(X; Y) = H(X \mid Y) + H(Y \mid X)$, or its normalized form $1 - I(X; Y)/H(X, Y)$, not $I(X; Y)$ itself.)
- **Formal counterexample**:
  `Papers.arxiv_2403_18685.not_infoGainBits_eq_zero_iff_eq` (`Papers/arxiv_2403_18685/InformationMeasures.lean`) establishes both failure directions explicitly on independent fair coins `Prod.fst` and `Prod.snd` over `Bool × Bool` with product measure `uniformBoolMeasure.prod uniformBoolMeasure`: `infoGainBits Prod.fst Prod.fst P₀ ≠ 0` and `infoGainBits Prod.fst Prod.snd P₀ = 0 ∧ Prod.fst ≠ Prod.snd`.
- **Sharp repair**:
  - Exact vanishing characterization of information gain: `Papers.arxiv_2403_18685.infoGainBits_eq_zero_iff_indepFun` proves $IG(X; Y) = 0 \iff X \perp_P Y$ (statistical independence).
  - Variation-of-information metric repair: `Papers.arxiv_2403_18685.variationOfInfoBits` ($VI(X, Y) = H(X \mid Y) + H(Y \mid X)$) satisfies `variationOfInfoBits_eq_jointEntropyBits_sub_infoGainBits`, `variationOfInfoBits_nonneg`, `variationOfInfoBits_comm`, `variationOfInfoBits_self`, `variationOfInfoBits_triangle`, and `variationOfInfoBits_eq_zero_iff` ($VI(X, Y) = 0 \iff H(X \mid Y) = 0 \land H(Y \mid X) = 0$).

---

### 2. Markov Blanket Conditioning Formula (`Capitulo02.tex:268–273`, )

- **Source statement** (`Capitulo02.tex:268–273`, , `arXiv:2403.18685v1`, Section 2.2):
  Given an attribute $A_i$ and $M_i \subset A - \{A_i\}$, $M_i$ is defined to be a Markov blanket for $A_i$ if and only if
  $$P(A - M_i - \{A_i\} \mid A, M_i) = P(A - M_i - \{A_i\} \mid M_i).$$
- **Discrepancy**:
  Conditioning on $(A, M_i)$ instead of $(A_i, M_i)$ conditions on the entire attribute set $A$, which already contains $A - M_i - \{A_i\}$. Consequently, the literal conditional distribution $P(A - M_i - \{A_i\} \mid A, M_i)$ is deterministic, forcing $H(A - M_i - \{A_i\} \mid M_i) = 0$ (`Papers.arxiv_2403_18685.condEntropyBits_eq_zero_of_isLiteralMarkovBlanket`). Thus the literal equation fails even for mutually independent non-degenerate fair coins where $M_i$ genuinely separates $A_i$ from the remaining attributes. In addition, Yu & Liu (2004, Def. 4) include the class variable $C$ alongside $A - M_i - \{A_i\}$ so that a Markov blanket shields $A_i$ from predicting $C$ as well as the other features.
- **Formal counterexample**:
  `Papers.arxiv_2403_18685.not_isLiteralMarkovBlanket_of_indepFairCoins` (`Papers/arxiv_2403_18685/FeatureRelevance.lean`) constructs three independent fair coins on `Fin 3 → Bool` with $i = 0$, $M = \{1\} \subset \{1, 2\}$, and class $C(\omega) = \omega_1$, proving both that the repaired Markov blanket condition holds (`IsMarkovBlanket`) and that the literal condition fails (`¬ IsLiteralMarkovBlanket`).
- **Sharp repair**:
  `Papers.arxiv_2403_18685.IsMarkovBlanket` adopts the Yu & Liu (2004) definition
  $$P(A - M_i - \{A_i\}, C \mid A_i, M_i) = P(A - M_i - \{A_i\}, C \mid M_i).$$
  Furthermore, `Papers.arxiv_2403_18685.isMarkovBlanket_iff_withoutClass_of_condProbEq_full` proves that whenever $P(C \mid A_i, S_i) = P(C \mid S_i)$ (as holds for every weakly relevant attribute), the repaired without-$C$ condition $P(A - M_i - \{A_i\} \mid A_i, M_i) = P(A - M_i - \{A_i\} \mid M_i)$ is equivalent to `IsMarkovBlanket`. Using this repaired definition, `condProbEq_of_isRedundantIn`, `isRedundantIn_condEntropyBits_eq`, and `isRedundantIn_infoGainBits_eq` prove that discarding any redundant feature preserves class predictability, conditional entropy, and information gain.
