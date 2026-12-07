# Number Rigid Determinantal Point Processes Induced by Generalized Cantor Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhaofeng Lin, Yanqi Qiu, and Kai Wang, *Number rigid determinantal point processes induced by generalized Cantor sets* (`arXiv:2407.14168v1`).

## Formalization Notes

Source: Zhaofeng Lin, Yanqi Qiu, Kai Wang, *Number rigid determinantal point processes induced by generalized Cantor sets*, `arXiv:2407.14168v1`.

- **Constructive existence of the determinantal point processes (`cantorDPP`, `cantorComplementDPP`)**: Building on the Macchi–Soshnikov–Shirai–Takahashi theorem in `PaperLib.Probability.PointProcess.DeterminantalExistence` (`ProbabilityTheory.soshnikovDeterminantalLaw`), `Papers/arxiv_2407_14168/SoshnikovPointConfig.lean` pushes forward Soshnikov's law on `LocallyFiniteMeasure X` to `PointConfig X` (`soshnikovPointConfigLaw`) and establishes diagonal factorial moments via power-series comparison on the probability generating functional. `Papers/arxiv_2407_14168/DeterminantalExistence.lean` proves full off-diagonal determinantal correlations (`isDeterminantalPointProcess_soshnikovPointConfigLaw`), verifies the Mercer contraction hypotheses for `fourierIndicatorKernel A` of any finite-volume Borel set `A ⊆ ℝ` (`isMercerContractionKernel_fourierIndicatorKernel`), and constructs `fourierIndicatorDPP`. In `Papers/arxiv_2407_14168/NumberRigidity.lean`, `Theorem 1.1` and `Theorem 1.2` are proved unconditionally for the constructed processes `cantorDPP α` ($\mathbb{P}_{K_C}$) and `cantorComplementDPP α` ($\mathbb{P}_{K_I}$), as well as universally for any `P` satisfying `IsDeterminantalPointProcess`.
- **Generalization and variance totalization guard in Proposition 1.3**: `Papers/arxiv_2407_14168/NumberRigidity.lean` formalizes the Ghosh–Peres linear-statistics criterion (`Proposition 1.3`) both for general locally finite configurations `LocallyFiniteMeasure E` on arbitrary Hausdorff Borel spaces (`ghosh_peres_number_rigid_locallyFiniteMeasure`, `ghosh_peres_number_rigid_real_locallyFiniteMeasure`, covering all locally compact Polish spaces and non-simple configurations in $\mathrm{Conf}(E)$) and for simple configurations `PointConfig E` on proper metric Borel spaces (`ghosh_peres_number_rigid`, `ghosh_peres_number_rigid_real`). The criterion includes explicit `MemLp ... 2 P` second-moment hypotheses so that finite variance holds genuinely rather than by Mathlib's junk-value totalization `variance X P = 0` for non-$L^2$ random variables.
- **Indexing convention**: The removal ratio sequence `α : ℕ → ℝ` is `0`-indexed in Lean (`α n` and `cantorGapLength α n` correspond to the `(n + 1)`-st removal ratio $\alpha_{n+1}$ and gap length $l_{n+1}$ in the paper), so the decay condition $\sum_{n=1}^{\infty} l_n^{1/4^{n/\delta}} < \infty$ is stated as `Summable (fun n : ℕ ↦ (cantorGapLength α n) ^ (1 / 4 ^ ((n + 1) / δ)))`.

## Source & Attribution

- **Title**: *Number rigid determinantal point processes induced by generalized Cantor sets*
- **Author(s)**: Zhaofeng Lin, Yanqi Qiu, Kai Wang
- **Copyright**: Copyright © 2024 Zhaofeng Lin, Yanqi Qiu, Kai Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14168 (`arXiv:2407.14168v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Generalized Cantor sets (Section 1.3)**: Recursive definition of the pre-Cantor closed blocks, removed middle open intervals $I_{n,k}$, generalized Cantor set $C = \bigcap_{n \ge 0} C_n$, open complement $I = [0, 1] \setminus C$, gap-length and ratio identities, Lebesgue measure formulas $m(I) = \sum_{n=0}^{\infty} 2^n l_n$ and $m(C) = \prod_{n=0}^{\infty} (1 - \alpha_n) \in [0, 1)$, compactness, empty interior, total disconnectedness, absence of isolated points, and continuum cardinality.
- **Fourier decay bounds (Section 2, Lemma A)**: Exact Fourier transform modulus of removed intervals and quadratic logarithmic upper bounds $|\widehat{\chi_C}(\xi)|^2, |\widehat{\chi_I}(\xi)|^2 \le \lambda \frac{1 + \log^\delta(1 + |\xi|)}{|\xi|^2}$ for $\xi \neq 0$ under $\sum_{n=0}^{\infty} l_n^{1 / 4^{(n+1)/\delta}} < \infty$.
- **Bufetov cutoff variance energy estimates (Section 3, Lemma B)**: Construction of Bufetov's logarithmic radial cutoff $\phi^{(r,R)}$, decomposition into the four active subdomains $D_1(r,R), \dots, D_4(r,R)$, asymptotic vanishing of the weighted $H^{1/2}$-type double-integral energy as $R \to +\infty$, and existence of bounded compactly supported cutoffs equal to $1$ on $[-r, r]$ with arbitrarily small energy.
- **Constructive existence of Fourier projection DPPs (`SoshnikovPointConfig.lean`, `DeterminantalExistence.lean`)**: Pushforward of Soshnikov's determinantal law to `PointConfig X`, exponential-moment bounds and factorial-moment derivation from the probability generating functional, polarization to off-diagonal correlation identities (`isDeterminantalPointProcess_soshnikovPointConfigLaw`), and verification of the Mercer contraction property for `fourierIndicatorKernel A` (`isMercerContractionKernel_fourierIndicatorKernel`), yielding the determinantal point processes `fourierIndicatorDPP`.
- **Ghosh–Peres number rigidity and main results (Sections 1.1, 1.2, and 1.4)**:
  - Reproducing Hermitian determinantal point process linear-statistic expectation and variance formula (`PaperLib.Probability.PointProcess.Determinantal.Basic`).
  - Ghosh–Peres linear-statistics sufficient condition for number rigidity (`Proposition 1.3`, `ghosh_peres_number_rigid_locallyFiniteMeasure` on `LocallyFiniteMeasure E` for Hausdorff Borel spaces, and `ghosh_peres_number_rigid` on `PointConfig E` for proper metric Borel spaces).
  - Existence (`cantorDPP α`, `cantorComplementDPP α`) and number rigidity of the determinantal point processes on $\mathbb{R}$ with respect to Lebesgue measure and correlation kernels $K_C(x, y) = \widehat{\chi_C}(x - y)$ and $K_I(x, y) = \widehat{\chi_I}(x - y)$ whenever $\sum_{n=0}^{\infty} l_n^{1 / 4^{(n+1)/\delta}} < \infty$ (`Theorem 1.1`, `cantorDPP_isNumberRigid`, `cantorComplementDPP_isNumberRigid`, `cantor_dpp_isNumberRigid`, `cantorComplement_dpp_isNumberRigid`, `cantor_and_complement_dpp_isNumberRigid`).
  - Constructive existence, for every $\theta \in [0, 1)$, of a generalized Cantor set with Lebesgue measure $\theta$ whose induced determinantal point processes $\mathbb{P}_{K_C}$ and $\mathbb{P}_{K_I}$ exist and are number rigid (`Theorem 1.2`, `exists_generalizedCantorSet_volume_eq_and_numberRigid`).

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_14168/CantorSet.lean` | Section 1.3 | `cantorLevelLength`, `cantorGapLength`, `generalizedCantorSet`, `cantorComplement`, `volume_real_generalizedCantorSet_eq_tprod`, `mk_generalizedCantorSet_eq_continuum` |
| `Papers/arxiv_2407_14168/BufetovCutoff.lean` | Section 3 | `bufetovCutoff`, `abs_log_one_add_sub_le`, `integrableOn_log_div_sub_one_sq`, `rpow_log_one_add_mul_le` |
| `Papers/arxiv_2407_14168/VarianceCutoff.lean` | Section 3 (Lemma B) | `weightedCutoffEnergy`, `setIntegral_weightedCutoffIntegrand_domain1_le`–`4_le`, `tendsto_weightedCutoffEnergy_bufetovCutoff`, `exists_cutoff_weighted_double_integral_lt` |
| `Papers/arxiv_2407_14168/FourierDecay.lean` | Section 2 (Lemma A) | `norm_fourier_indicator_cantorRemovedInterval`, `tsum_two_pow_mul_abs_sin_le`, `fourier_decay_cantorComplement`, `fourier_decay_generalizedCantorSet` |
| `Papers/arxiv_2407_14168/SoshnikovPointConfig.lean` | Section 1.4 | `soshnikovPointConfigLaw`, `isProbabilityMeasure_soshnikovPointConfigLaw`, `integrable_ncard_pow_soshnikovPointConfigLaw`, `factorial_moment_diag_of_soshnikovPointConfigLaw` |
| `Papers/arxiv_2407_14168/DeterminantalExistence.lean` | Section 1.4 | `isMercerContractionKernel_fourierIndicatorKernel`, `isDeterminantalPointProcess_soshnikovPointConfigLaw`, `fourierIndicatorDPP`, `isDeterminantalPointProcess_fourierIndicatorDPP` |
| `Papers/arxiv_2407_14168/NumberRigidity.lean` | Sections 1.2 & 1.4 (Prop. 1.3, Thms. 1.1 & 1.2) | `ghosh_peres_number_rigid_locallyFiniteMeasure`, `ghosh_peres_number_rigid`, `cantorDPP`, `cantorComplementDPP`, `cantorDPP_isNumberRigid`, `cantorComplementDPP_isNumberRigid`, `cantor_dpp_isNumberRigid`, `cantorComplement_dpp_isNumberRigid`, `exists_generalizedCantorSet_volume_eq_and_numberRigid` |
