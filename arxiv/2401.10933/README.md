# Formalization of arXiv:2401.10933 — *On the class of almost subadditive weight functions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Gerhard Schindl, *On the class of almost subadditive weight functions* ([arXiv:2401.10933](https://arxiv.org/abs/2401.10933))
- **Source**: `Comparisonweightfunction.tex`
- **Root umbrella**: `Papers/arxiv-2401.10933.lean` (`Papers.arxiv_2401_10933`)
- **Reused `PaperLib` foundations**: `PaperLib.Analysis.Ultradifferentiable.Weight` (`IsWeightSeq`, `IsProperWeight`, `HasModerateGrowth`, `ExpEquiv`, `weightQuot`, `assocWeight`, `quotCount`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

Two harmless proof-only slips in the text (choosing $K := C + 2 > C$ instead of $K := C - \epsilon$ on line 392 of the proof of Theorem 3.3, and enforcing the auxiliary two-sided sandwich Eqs. (3.23)–(3.24) for $j \ge 2$ with base $(d_1, c_1) = (1, 1)$ in Case (b) of Theorem 3.7) are handled internally without altering any theorem statement.

## Source & Attribution

- **Title**: *On the class of almost subadditive weight functions*
- **Author(s)**: Gerhard Schindl
- **Copyright**: Copyright © 2024 Gerhard Schindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10933 (`arXiv:2401.10933v2`); DOI: https://doi.org/10.1016/j.jmaa.2024.128682; J. Math. Anal. Appl. 541, no. 1, 128682, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Weight Functions, BMT Growth Conditions, and Integral Transform $\kappa_\omega$ (`Defs.lean`, `GrowthIndex.lean`)**:
   - Formalizes weight functions $\omega : \mathbb{R} \to \mathbb{R}$ on $[0, +\infty)$ (`IsWeightFun`), Braun–Meise–Taylor conditions $(\omega_1)$–$(\omega_5)$, $(\omega_{\mathrm{nq}})$, $(\omega_{\mathrm{snq}})$, normalization, `IsBMTWeight`, asymptotic dominance and equivalence (`WeightDominates`, `WeightEquiv`), subadditivity (`IsSubadditiveWeight`), almost subadditivity (`IsAlmostSubadditive`), and generalized almost subadditivity (`IsAlmostSubadditiveFrom`, `IsGenAlmostSubadditive`).
   - Formalizes $(P_{\omega,\gamma})$ (`HasGrowthProp`, guarding `Filter.limsup` in $\mathbb{R}$ with `IsBoundedUnder`) and the `ENNReal`-valued growth index $\gamma(\omega)$ (`growthIndex`), proving $\gamma(\omega) > 0 \iff (\omega_1)$, $\gamma(\omega) > 1 \iff (\omega_{\mathrm{snq}}) \iff \omega \sim \kappa_\omega$, concavity and subadditivity of $\kappa_\omega$, power-substitution scaling $\gamma(\omega^{1/s}) = s \gamma(\omega)$, equivalence invariance $\sigma \sim \tau \implies \gamma(\sigma) = \gamma(\tau)$, $\gamma(\omega) \le 1$ for quasianalytic weights, and $(\omega_{\mathrm{nq}}) \implies (\omega_5) \implies (\omega_2)$.
2. **Associated Weight Functions $\omega_M$ and Sequence Bridges (`AssociatedWeight.lean`, `SeqGrowthCriterion.lean`)**:
   - Proves from first principles under standard Lean axioms all cited characterizations for $M \in \mathcal{LC}$ (`IsLCWeightSeq`) and $\omega_M$ (`assocWeightFun`): normalization, continuity, $(\omega_3)$, $(\omega_4)$, the root-ratio and $(\beta_3)$ characterizations of $(\omega_1)$, Komatsu's equivalence $(\omega_{\mathrm{nq}}) \iff (\mathrm{nq})$, moderate-growth $(\mathrm{mg})$ characterizations via $\sup_j \mu_{2j}/\mu_j < +\infty$, $\sup_k \mu_k / M_k^{1/k} < +\infty$, and equivalence with dilated sequences $\widetilde{M}^c_j = M_{cj}^{1/c}$, the quotient `liminf` upper bound $\gamma(\omega_M) \le \beta$ under $(\mathrm{mg})$, non-equivalence of $\omega_M, \omega_N$ under unbounded quotient ratios, and $(\omega_5) \iff (M_j / j!)^{1/j} \to +\infty \iff \mu_j / j \to +\infty$.
3. **Almost Subadditivity vs. $\gamma(\omega)$ and Abstract Counterexample Families (`AlmostSubadditive.lean`)**:
   - Proves Lemma 3.1: generalized almost subadditivity above $q_0 > 1/2$ forces $\gamma(\omega) \ge \frac{\log 2}{\log 2 + \log q_0} > 0$, threshold $q_0 = 1/2$ forces $\gamma(\omega) = +\infty$, almost subadditivity forces $\gamma(\omega) \ge 1$, and almost subadditive quasianalytic weights satisfy $\gamma(\omega) = 1$, together with Remark 3.2 criticality of $1/2$ and $(\omega_1)$ converses.
   - Proves Theorem 3.3 (`abanin_main_thm`) and Remark 3.5 (`gen_abanin_main_thm`), assigning to every weight $\omega$ with $\gamma(\omega) < +\infty$ an uncountable pairwise non-equivalent family $\tau_a = \omega^{1/a}$ ($a \in \mathcal{I}_\omega$) without almost subadditive equivalents, plus Example 3.4 (`gevreyWeight`, `logPowerWeight`).
4. **Explicit Dyadic Sequences and Negative Resolution of Abanin–Tien's Question (`DyadicSeq.lean`, `DyadicExamples.lean`, `MainTheorems.lean`)**:
   - Constructs the unified dyadic template (`dyadicA`, `dyadicB`, `dyadicQuot`, `dyadicSeq`, $\beta = \frac{1}{2} + \frac{1}{2}\frac{\log 2}{\log 3}$) and instantiates all four explicit families: `nqDyadicSeq` (Theorem 3.6), `qaCaseASeq`, `qaCaseBSeq`, and `qaCaseCSeq` (Theorem 3.7, Cases (a)–(c)), resolving Abanin and Tien's open question in the negative (`neg_abanin_tien_question`, `neg_abanin_tien_question_normalized`) and certifying joint hypothesis satisfiability on concrete intended-domain witnesses.

## Source-to-Lean Correspondence

| Paper Item (`Comparisonweightfunction.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Abanin–Tien open question (lines 110–118) | `MainTheorems.lean` | `neg_abanin_tien_question_normalized`, `neg_abanin_tien_question` |
| Sec. 2.1–2.2, Defs. 2.1–2.2, $(\omega_1)$–$(\omega_5)$, $(\omega_{\mathrm{nq}})$, $(\omega_{\mathrm{snq}})$, $\preceq$, $\sim$, $(\omega_{\mathrm{sub}})$, `(2.1)` (lines 132–196) | `Defs.lean`, `AlmostSubadditive.lean` | `IsWeightFun`, `HasOmega1`–`HasOmega5`, `IsNonQuasianalyticWeightFun`, `HasStrongNonQuasianalytic`, `IsNormalizedWeightFun`, `IsBMTWeight`, `WeightDominates`, `WeightEquiv`, `IsAlmostSubadditive`, `IsSubadditiveWeight`, `IsBMTWeight.exists_isNormalizedWeightFun_weightEquiv` |
| Sec. 2.3, $(P_{\omega,\gamma})$, $\gamma(\omega)$, Rem. 2.3 `(i)`–`(v)`, Rem. 2.4 `(i)`–`(ii)` (lines 197–245) | `Defs.lean`, `GrowthIndex.lean` | `HasGrowthProp`, `growthIndex`, `kappaWeight`, `rpowWeight`, `IsWeightFun.growthIndex_pos_iff_hasOmega1`, `IsWeightFun.one_lt_growthIndex_iff_hasStrongNonQuasianalytic`, `IsWeightFun.hasStrongNonQuasianalytic_iff_weightEquiv_kappaWeight`, `IsWeightFun.isSubadditiveWeight_kappaWeight`, `IsWeightFun.growthIndex_rpowWeight`, `WeightEquiv.growthIndex_eq`, `IsWeightFun.growthIndex_le_one_of_isQuasianalyticWeightFun`, `IsWeightFun.hasOmega5_of_isNonQuasianalyticWeightFun` |
| Sec. 2.4, $\mathcal{LC}$, $(\mathrm{mg})$, $(\mathrm{nq})$, $(\beta_3)$, $\omega_M$, Rem. 2.5 (lines 247–286) | `Defs.lean`, `AssociatedWeight.lean` | `IsLCWeightSeq`, `HasSeqModerateGrowth`, `IsNonQuasianalyticSeq`, `HasBeta3`, `SeqEquiv`, `assocWeightFun`, `IsLCWeightSeq.isBMTWeight_assocWeightFun_iff_hasOmega1`, `IsLCWeightSeq.hasOmega1_assocWeightFun_iff_exists_liminf_rpow_gt_one`, `IsLCWeightSeq.hasBeta3_iff_hasOmega1_assocWeightFun`, `IsLCWeightSeq.isNonQuasianalyticWeightFun_assocWeightFun_iff`, `IsLCWeightSeq.hasSeqModerateGrowth_iff_bdd_quot_two` |
| Sec. 3.1, Lemma 3.1, Rem. 3.2, Thm. 3.3, Ex. 3.4, Rem. 3.5 (lines 291–413) | `AlmostSubadditive.lean`, `MainTheorems.lean` | `IsWeightFun.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom`, `IsWeightFun.growthIndex_eq_top_of_isAlmostSubadditiveFrom_half`, `IsWeightFun.one_le_growthIndex_of_isAlmostSubadditive`, `IsWeightFun.growthIndex_eq_one_of_isAlmostSubadditive_of_isQuasianalytic`, `IsWeightFun.not_isAlmostSubadditiveFrom_of_lt_half`, `IsWeightFun.growthIndex_pos_iff_isGenAlmostSubadditive`, `abanin_main_thm`, `gen_abanin_main_thm`, `gevreyWeight`, `logPowerWeight`, `gevreyWeight_half_witness`, `gevreyWeight_two_witness` |
| Sec. 3.2, Thm. 3.6 (Steps I–V, lines 415–607) | `SeqGrowthCriterion.lean`, `DyadicSeq.lean`, `DyadicExamples.lean`, `MainTheorems.lean` | `IsLCWeightSeq.growthIndex_assocWeightFun_le_of_liminf_quot_le`, `IsLCWeightSeq.not_weightEquiv_assocWeightFun_of_unbounded_quot_div`, `dyadicSeq`, `schindlBeta`, `nqDyadicSeq`, `isNonQuasianalyticSeq_nqDyadicSeq`, `abanin_example_thm_family`, `abanin_example_thm`, `nqDyadicSeq_three_witness` |
| Sec. 3.3, $(\omega_5)$ vs. $\mu_j / j$ preliminaries & Thm. 3.7 (Cases `(a)`–`(c)`, lines 609–731) | `AssociatedWeight.lean`, `DyadicSeq.lean`, `DyadicExamples.lean`, `MainTheorems.lean` | `IsLCWeightSeq.hasOmega5_assocWeightFun_iff_tendsto_div_factorial`, `IsLCWeightSeq.tendsto_div_factorial_iff_tendsto_quot_div`, `IsLCWeightSeq.tendsto_quot_div_of_isNonQuasianalyticSeq`, `qaCaseASeq`, `qaCaseBSeq`, `qaCaseCSeq`, `abanin_example_thm1_case_a`, `abanin_example_thm1_case_b`, `abanin_example_thm1_case_c`, `abanin_example_thm1` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2401.10933/Defs.lean` | 801 |
| `Papers/arxiv-2401.10933/GrowthIndex.lean` | 965 |
| `Papers/arxiv-2401.10933/AssociatedWeight.lean` | 1,392 |
| `Papers/arxiv-2401.10933/SeqGrowthCriterion.lean` | 609 |
| `Papers/arxiv-2401.10933/AlmostSubadditive.lean` | 951 |
| `Papers/arxiv-2401.10933/DyadicSeq.lean` | 997 |
| `Papers/arxiv-2401.10933/DyadicExamples.lean` | 1,497 |
| `Papers/arxiv-2401.10933/MainTheorems.lean` | 498 |
| `Papers/arxiv-2401.10933.lean` | 125 |
| **Total (`Papers/arxiv-2401.10933*`)** | **7,835** |
