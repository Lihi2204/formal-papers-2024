# Lean 4 Formalization of `arXiv:2409.12744`

**Optimal Coding for Randomized Kolmogorov Complexity and Its Applications**

## Source & Attribution

- **Title**: *Optimal Coding for Randomized Kolmogorov Complexity and Its Applications*
- **Author(s)**: Shuichi Hirahara, Zhenjian Lu, Mikito Nanashima
- **Copyright**: Copyright © 2024 Shuichi Hirahara, Zhenjian Lu, Mikito Nanashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12744 (`arXiv:2409.12744v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers Shuichi Hirahara, Zhenjian Lu, and Mikito Nanashima, *Optimal Coding for Randomized Kolmogorov Complexity and Its Applications* (`arXiv:2409.12744v1`) in Lean 4 (`v4.36.0`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no megatheorem axioms:

- **Sound definitions, coding theorems, and OWF characterizations formalized in full:** All Section 3 preliminaries (Theorem 3.1, Lemma 3.2, the `K` vs. `rK^t` comparison fact, Lemma 3.4, Lemma 3.5, Lemma 3.6, and Theorem 3.7), the Section 4 next-bits-predictability coding meta-theorem (Proposition 4.4, Proposition 4.5, Theorem 4.6, Lemma 4.7, and Lemma 4.8), the optimal conditional coding theorems (Lemma 4.9, Lemma 4.10, Theorem 4.11, and Theorem 4.12), optimal average-case and almost-optimal worst-case coding (Theorems 1.2, 1.3, 4.13, and 4.14), error reduction and wrong-code bounds (Lemma 4.20 and Lemma 4.23), the uniform Haitner–Mazor–Silbak / OWF compression equivalence (Theorem 1.4, proved directly without Lemma 4.22), the infinitely-often and almost-everywhere Symmetry of Information ↔ OWF characterizations (Theorem 1.1, the almost-everywhere OWF characterization theorem, and all intermediate Section 5 lemmas 5.1–5.10), and the Section 6 average-case hardness of `rK^t` ↔ OWF characterization (Lemma 6.1, Lemma 6.2, Proposition 6.3, and the headline `rK^t` ↔ OWF equivalence).
- **Refuted Technical Lemma & Dependent Omission:** In Section 4, technical Lemma 4.22 (`sec_codingthm.tex:448-451`) does not hold literally and is refuted under all standing and local hypotheses by explicit counterexamples (`Papers.arxiv_2409_12744.disprove_HMS_tech` and `Papers.arxiv_2409_12744.disprove_HMS_tech_bits`), paired with the concrete standing-hypothesis non-vacuity witness `Papers.arxiv_2409_12744.hmsTech_nonvacuous`. Its strictly dependent intermediate result Theorem 4.21 (`sec_codingthm.tex:433-435`), whose proof at `sec_codingthm.tex:461-488` invokes Lemma 4.22, is omitted without conditional wrappers. Crucially, the headline OWF characterization Theorem 1.4 (`main.tex:383`) is unaffected and is proved unconditionally via `Papers.arxiv_2409_12744.thm_charOWF`.

## Refuted Key Results

- **Lemma 4.22 (`sec_codingthm.tex:448-451`)** — refuted unconditionally under standard Lean axioms by `Papers.arxiv_2409_12744.disprove_HMS_tech` (natural-log KL divergence) and `Papers.arxiv_2409_12744.disprove_HMS_tech_bits` (base-2 KL divergence), using the standing non-vacuity witness `Papers.arxiv_2409_12744.hmsTech_nonvacuous` in `RefutedHMSTech.lean`.
  - **Downstream result omitted:** Theorem 4.21 (`sec_codingthm.tex:433-435`) is omitted rather than wrapped conditionally because its proof (`sec_codingthm.tex:461-488`) relies directly on refuted Lemma 4.22 (`sec_codingthm.tex:463`); the downstream headline equivalence Theorem 1.4 (`main.tex:383`) is proved unconditionally without Lemma 4.22 or Theorem 4.21 in `UniformHMS.lean` (`Papers.arxiv_2409_12744.thm_charOWF`).

## Formalization Notes

1. **Counterexample to Lemma 4.22 (`sec_codingthm.tex:448-451`) and Direct Proof of Theorem 1.4 (`main.tex:383`):**
   Lemma 4.22 asserts that if a samplable family $\mathcal{D} = \{\mathcal{D}_n\}$ over $\{0, 1\}^{\ell(n)}$ fails to have uniform next-bit pseudoentropy $k(n)$, then there is a uniform PPT predictor $P$ whose induced distribution $\mathcal{D}_n^P$ satisfies $\mathrm{KL}(\mathcal{D}_n \,\|\, \mathcal{D}_n^P) \le k(n) - H(\mathcal{D}_n)$ infinitely often. In `RefutedHMSTech.lean`, the counterexample family `ceDist` constructs a samplable distribution family $\mathcal{D} = \{\mathcal{D}_n\}$ with threshold $k(n) = 1$ and entropy $H(\mathcal{D}_n) < 1$ satisfying $1 - H(\mathcal{D}_n) = O(1/(n+2)^2)$ that diagonalizes against uniform PPT predictors: $\mathcal{D}$ lacks uniform next-bit pseudoentropy $1$ (`not_uniformNextBitPseudoentropy_ceDist`), yet every uniform PPT predictor $P$ incurs KL divergence $\mathrm{KL}(\mathcal{D}_n \,\|\, \mathcal{D}_n^P) > 1 - H(\mathcal{D}_n)$ for all sufficiently large $n$ (`Papers.arxiv_2409_12744.hmsTech_nonvacuous`). This yields `Papers.arxiv_2409_12744.disprove_HMS_tech` (natural-log KL) and `Papers.arxiv_2409_12744.disprove_HMS_tech_bits` (base-2 KL). Because the paper's proof of Theorem 4.21 (`sec_codingthm.tex:461-488`) depends directly on Lemma 4.22, Theorem 4.21 is omitted; instead, `Papers.arxiv_2409_12744.thm_charOWF` proves Theorem 1.4 (`main.tex:383`) directly by constructing an infinitely-often pseudorandom generator from any `IOOneWay` function (`IOOneWay.exists_ioprg_stretch` in `IOPRG.lean`) and using `ampCodec_pointwise` (`AmpCodec.lean`) together with `thm_optimalCodingAE` (`OptimalCoding.lean`).

2. **Threshold Factor at $\delta \ge 1/2$ in Proposition 4.5 (`sec_codingthm.tex:36-39`):**
   For $\delta \in [0, 1]$, Proposition 4.5 writes $\Pr_{x \sim \mathcal{D}}[x \text{ has a } \delta\text{-light next-bit}] \le n\delta$. At $\delta = 1/2$ and $n = 1$, the uniform distribution over $\{0, 1\}^1$ has both conditional next-bit probabilities equal to $1/2 \le \delta$, giving probability $1 > 1 \cdot (1/2) = n\delta$. This boundary witness is verified by `Papers.arxiv_2409_12744.counterexample_prop_large_conditional`. The sharp bound $n\delta$ holds for all $\delta < 1/2$ (`Papers.arxiv_2409_12744.prob_hasLightNextBit_le`), and the factor-$2$ bound $2n\delta$ holds unconditionally for all $\delta \ge 0$ (`Papers.arxiv_2409_12744.prob_hasLightNextBit_le_two_mul`).

3. **Minor Notational Clarifications in Section 6 (`sec_avghardness.tex`, `main.tex:294-314`):**
   - In Proposition 6.3 (`sec_avghardness.tex:24`), the high-probability parameter is printed as $1 - 2^k$ instead of the intended $1 - 1/2^k$; `Papers.arxiv_2409_12744.valid_typo_witness` checks that $1 - 2^k \le 0$ for all $k \in \mathbb{N}$, and `Papers.arxiv_2409_12744.lemma_validVerifier` formalizes the intended $1 - 1/2^k$ threshold.
   - In the proof of Lemma 6.2 (`sec_avghardness.tex:86-88`, applied in reverse at `sec_avghardness.tex:103`), `Papers.arxiv_2409_12744.lp_typo_witness` notes the direction difference between the upper bound and its negated lower bound used by `Papers.arxiv_2409_12744.lemma_lpOwfCond`.
   - In the average-case hardness of `rK^t` characterization theorem (`main.tex:299`), item (2) prints the domain of $\lambda$ as $[0, 1]$ rather than $[0, 1)$; `Papers.arxiv_2409_12744.owf_rkt_lam_one_witness` checks why $\lambda = 1$ makes $1 - \lambda = 0$ in the $1/(1 - \lambda)$ amplification step at `sec_avghardness.tex:169`. `Papers.arxiv_2409_12744.thm_owfRkt` uses the intended $\lambda \in [0, 1)$ domain and bivariate polynomial time threshold $c(n + k + 2)^d \le t$ capturing both input length $n$ and error parameter $k$.

## Theorem Inventory

| Paper Reference | Formalized Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- |
| Theorem 3.1 (`sec_preliminaries.tex:23`) | `Papers.arxiv_2409_12744.levin_coding_computable`, `levin_coding_computablePair_cond`, `levin_coding_computablePair_joint`, `levin_coding_computablePair_snd` | `LevinCoding.lean` | Formalized |
| Lemma 3.2 (`sec_preliminaries.tex:29`) | `Papers.arxiv_2409_12744.incompressible_kPlain` | `ShallowAndCoding.lean` | Formalized |
| Fact on `K` vs. `rK^t` (`sec_preliminaries.tex:36`) | `Papers.arxiv_2409_12744.exists_condKPlain_le_condRK_add`, `exists_kPlain_le_rk_add` | `Preliminaries.lean` | Formalized |
| Lemma 3.4 (`sec_preliminaries.tex:43`) | `Papers.arxiv_2409_12744.rk_success_amplification`, `condRK_success_amplification` | `ShallowAndCoding.lean` | Formalized |
| Lemma 3.5 (`sec_preliminaries.tex:54`) | `Papers.arxiv_2409_12744.random_string_computationally_shallow`, `pk_coding_theorem` | `ShallowAndCoding.lean` | Formalized |
| Lemma 3.6 (`sec_preliminaries.tex:63`) | `Papers.arxiv_2409_12744.thm_nextBitExtrapolation_io`, `thm_nextBitExtrapolation_ae` | `NextBitExtrapolation.lean` | Formalized |
| Theorem 3.7 (`sec_preliminaries.tex:71`) | `Papers.arxiv_2409_12744.thm_extrapolation_io`, `thm_extrapolation_ae` | `Extrapolation.lean` | Formalized |
| Proposition 4.4 (`sec_codingthm.tex`) | `Papers.arxiv_2409_12744.lightCountRange_mono_delta` | `Preliminaries.lean` | Formalized |
| Proposition 4.5 (`sec_codingthm.tex:36`) | `Papers.arxiv_2409_12744.prob_hasLightNextBit_le`, `prob_hasLightNextBit_le_two_mul`, `counterexample_prop_large_conditional` | `Preliminaries.lean` | Repaired ($\delta < 1/2$ / $2n\delta$) |
| Theorem 4.6 (`sec_codingthm.tex:47`) | `Papers.arxiv_2409_12744.thm_nbpToCoding` | `ArithmeticCoding.lean` | Formalized |
| Lemma 4.7 (`sec_codingthm.tex:61`) | `Papers.arxiv_2409_12744.lemma_nextBitPredictor` | `NextBitPredictor.lean` | Formalized |
| Lemma 4.8 (`sec_codingthm.tex:163`) | `Papers.arxiv_2409_12744.lemma_arithmeticEncoding` | `ArithmeticCoding.lean` | Formalized |
| Lemma 4.9 (`sec_codingthm.tex:246`) | `Papers.arxiv_2409_12744.lemma_aeExtToNBA` | `OptimalCoding.lean` | Formalized |
| Lemma 4.10 (`sec_codingthm.tex:255`) | `Papers.arxiv_2409_12744.lemma_ioExtToNBA` | `OptimalCoding.lean` | Formalized |
| Theorem 4.11 (`sec_codingthm.tex:263`) | `Papers.arxiv_2409_12744.thm_optimalCodingIO` | `OptimalCoding.lean` | Formalized |
| Theorem 4.12 (`sec_codingthm.tex:294`) | `Papers.arxiv_2409_12744.thm_optimalCodingAE` | `OptimalCoding.lean` | Formalized |
| Theorems 1.2 & 4.13 (`sec_codingthm.tex:333`, `main.tex:359`) | `Papers.arxiv_2409_12744.thm_optAvgCodingApprox` | `NBPCoding.lean` | Formalized |
| Theorems 1.3 & 4.14 (`sec_codingthm.tex:362`) | `Papers.arxiv_2409_12744.thm_almostOptWstCoding_codec`, `thm_almostOptWstCoding` | `NBPCoding.lean` | Formalized |
| Lemma 4.20 (`sec_codingthm.tex:428`) | `Papers.arxiv_2409_12744.lemma_reducingError` | `AmpCodec.lean` | Formalized |
| Theorem 4.21 (`sec_codingthm.tex:433`) | — | — | Omitted (depends on refuted Lemma 4.22) |
| Lemma 4.22 (`sec_codingthm.tex:448`) | `Papers.arxiv_2409_12744.disprove_HMS_tech`, `disprove_HMS_tech_bits`, `hmsTech_nonvacuous` | `RefutedHMSTech.lean` | Refuted |
| Lemma 4.23 (`sec_codingthm.tex:454`) | `Papers.arxiv_2409_12744.lemma_wrongCode` | `AmpCodec.lean` | Formalized |
| Theorem 1.4 (`main.tex:383`) | `Papers.arxiv_2409_12744.thm_charOWF` | `UniformHMS.lean` | Formalized (unconditional) |
| Theorem 1.1 (`main.tex:177`) | `Papers.arxiv_2409_12744.thm_OWF_io` | `SymmetryOfInfoIO.lean` | Formalized |
| Lemma 5.1 (`sec_SoI.tex:22`) | `Papers.arxiv_2409_12744.lemma_avgCodingToSoI_io` | `SymmetryOfInfoIOBase.lean` | Formalized |
| Lemma 5.2 (`sec_SoI.tex:28`) | `Papers.arxiv_2409_12744.lemma_optimalCodingIO_KVersion` | `SymmetryOfInfoIOBase.lean` | Formalized |
| Lemma 5.4 (`sec_SoI.tex:106`) | `Papers.arxiv_2409_12744.lemma_avgSoIToNoOWF_io` | `SymmetryOfInfoIO.lean` | Formalized |
| Almost-everywhere OWF characterization theorem (`main.tex:229`) | `Papers.arxiv_2409_12744.thm_OWF_ae` | `SymmetryOfInfo.lean` | Formalized |
| Optimal coding (AE `K`-version) (`sec_SoI.tex`) | `Papers.arxiv_2409_12744.lemma_optimalCodingAE_KVersion` | `SymmetryOfInfoAELemmas.lean` | Formalized |
| Average-case coding → SoI (AE) (`sec_SoI.tex`) | `Papers.arxiv_2409_12744.lemma_avgCodingToSoI_ae` | `SymmetryOfInfoAELemmas.lean` | Formalized |
| Lemma 5.7 (`sec_SoI.tex:219`) | `Papers.arxiv_2409_12744.lemma_codingAvgToWorst` | `SymmetryOfInfoCoding.lean` | Formalized |
| Lemma 5.8 (`sec_SoI.tex:297`) | `Papers.arxiv_2409_12744.lemma_codingWorstToAvg` | `SymmetryOfInfoAELemmas.lean` | Formalized |
| Lemma 5.9 (`sec_SoI.tex:325`) | `Papers.arxiv_2409_12744.lemma_soiAvgToWorst` | `SymmetryOfInfo.lean` | Formalized |
| Lemma 5.10 (`sec_SoI.tex:332`) | `Papers.arxiv_2409_12744.lemma_soiWorstToAvg` | `SymmetryOfInfo.lean` | Formalized |
| Average-case SoI → no IO-OWF (AE) (`sec_SoI.tex`) | `Papers.arxiv_2409_12744.lemma_avgSoIToNoOWF_ae` | `SymmetryOfInfoAEOWF.lean` | Formalized |
| Worst-case SoI with depth → no IO-OWF (`sec_SoI.tex`) | `Papers.arxiv_2409_12744.lemma_worstSoICDToNoOWF_ae` | `SymmetryOfInfoAEOWF.lean` | Formalized |
| Lemma 6.1 (`sec_avghardness.tex:9`) | `Papers.arxiv_2409_12744.lemma_liuPassMinRKT` | `AvgHardnessPart1.lean` | Formalized |
| Lemma 6.2 (`sec_avghardness.tex:14`) | `Papers.arxiv_2409_12744.lemma_lpOwfCond` | `AvgHardnessPart3.lean` | Formalized |
| Proposition 6.3 (`sec_avghardness.tex:23`) | `Papers.arxiv_2409_12744.lemma_validVerifier_pad`, `lemma_validVerifier`, `valid_typo_witness` | `AvgHardnessPart1.lean` | Formalized ($1 - 1/2^k$) |
| Average-case hardness of `rK^t` ↔ OWF theorem (`main.tex:294`) | `Papers.arxiv_2409_12744.thm_owfRkt`, `owf_rkt_lam_one_witness` | `AvgHardness.lean` | Formalized ($\lambda \in [0, 1)$) |

## Upstream Libraries Used

- **`CslibFrontier.Computability.Kolmogorov.*`**: `DescriptionMethod`, `universal`, `condUniversal`, `ecomplexity`, `etimeBoundedComplexity`, self-delimiting codes, and Kolmogorov uncomputability / incompressibility.
- **`CslibFrontier.Computability.Machines.Turing.MultiTape.*`**: `Universal`, `universalTMRunFor`, `frame`, `unframe`, `dropFrame`, `BoundedPrefix`, and polynomial-time complexity (`ComputableInPolyTime`, `encBits`, `encUnary`, `encBool`, `encNat`, `encPair`, `encList`).
- **`CslibFrontier.Computability.Probabilistic.*`**: `ProbComp`, `IsPPT`, `IsPPTOn`, `CoinTape`, `LinearHash`, `Sampling`, `UniformNat`, and PPT capture theorems.
- **`CslibFrontier.Crypto.*`**: `OneWay`, `WeakOneWay`, `PseudorandomGenerator`, `PseudorandomGenerator.ofNextBit`, pseudoentropy / three-source extraction machinery (`IOPRG`), `Game.Statistical`, and `Negligible`.
- **`CslibFrontier.Probability.*`**: `BitString`, `BitString.listRows`, `Entropy`, `StatisticalDistance`, `KL` divergence (`klDiv`), and `PMF` utilities.
- **`Cslib` & `Mathlib`**: `Polynomial`, `Filter` (`atTop`, `Frequently`, `Eventually`), `PMF`, `ℝ≥0∞` / `ℕ∞`, and real/rational analysis.
