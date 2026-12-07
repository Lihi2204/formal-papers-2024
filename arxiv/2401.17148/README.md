# Entropy and Curvature: Beyond the Peres–Tetali Conjecture (`arXiv:2401.17148`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `draft.tex` (`arXiv:2401.17148v2`, Pietro Caputo, Florentin Münch, and Justin Salez, *Entropy and curvature: Beyond the Peres-Tetali conjecture*, DOI `10.1090/tran/9395`).

### 1. Rate-Increment Index Range in Mean-Field Zero-Range MLSI (Section 3.5, Corollary 7)

- **Source location**: `draft.tex`, Section 3.5, Corollary 7 (displayed definition of $\delta$, lines 630–635).
- **Note**: In Section 3.5, the rate monotonicity assumption (Eq. (39), line 594) is stated over $k \in [m] = \{1, \ldots, m\}$ as $r_i(k) \ge r_i(k - 1)$ (with the convention $r_i(0) = 0$). In Corollary 7 (line 633), the minimal rate increment is written with the shifted difference
  $$\delta := \min_{i \in [n],\, k \in [m]} \{r_i(k + 1) - r_i(k)\}.$$
  In an $m$-particle zero-range process, the $(m - 1)$-particle background configuration $Z_t$ in the attractiveness coupling takes site occupations $Z_t(u) \in \{0, 1, \ldots, m - 1\}$, so the conditional jump rates of the auxiliary walks $I_t, J_t$ involve the increments $r_u(k + 1) - r_u(k)$ for $k \in \{0, 1, \ldots, m - 1\}$, i.e., $r_u(k) - r_u(k - 1)$ for $k \in [m]$. The literal $k \in [m]$ range in Corollary 7 omits the $0 \to 1$ increment $r_i(1) - r_i(0) = r_i(1)$ and instead evaluates the unreachable increment $r_i(m + 1) - r_i(m)$, which does not enter the $m$-particle generator.
- **Counterexample (`Papers.arxiv_2401_17148.zrp_literal_delta_counterexample` in `ZeroRangeMeanField.lean`)**: For $n = 2$ sites, $m = 1$ particle, uniform mean-field routing $G_{ij} = \nu_j = 1/2$, and monotone positive rates $r_i(0) = 0$, $r_i(1) = 1$, $r_i(k) = 10$ ($k \ge 2$), all standing assumptions of Section 3.5 hold (including irreducibility, positivity of $r_i$ on $\{1, 2, \ldots\}$, and global monotonicity $r_i(k) \ge r_i(k - 1)$ for all $k \ge 1$). The literal formula `zrpLiteralDelta 1 r` equals $r_i(2) - r_i(1) = 9$, whereas the $1$-particle generator is a symmetric $2$-state chain jumping at rate $1/2$ with exact entropy decay rate $1$. At $t = \log 2$ and $\mu = \delta_{(1, 0)}$, the Lean proof verifies strictly
  $$e^{-9 \log 2} H(\mu \mid \pi) < H(\mu P_{\log 2} \mid \pi).$$
- **Amended statement (`Papers.arxiv_2401_17148.zrp_meanField_mlsi` in `ZeroRangeMeanField.lean`)**: Defining the minimal rate increment over the active transitions
  $$\delta := \min_{i \in [n],\, k \in [m]} \{r_i(k) - r_i(k - 1)\} = \min_{i \in [n],\, 0 \le k < m} \{r_i(k + 1) - r_i(k)\}$$
  (`zrpMinRateIncrement m r`), the mean-field ZRP satisfies the uniform Modified Log-Sobolev Inequality $H(\mu P_t \mid \pi) \le e^{-\delta t} H(\mu \mid \pi)$ for all probability laws $\mu$ and all $t \ge 0$.

## Source & Attribution

- **Title**: *Entropy and curvature: Beyond the Peres-Tetali conjecture*
- **Author(s)**: Pietro Caputo, Florentin Münch, Justin Salez
- **Copyright**: Copyright © 2025 Pietro Caputo, Florentin Münch, Justin Salez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17148 (`arXiv:2401.17148`); DOI: https://doi.org/10.1090/tran/9395; Transactions of the American Mathematical Society (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a complete Lean 4 formalization of the compiled results and proofs in `draft.tex` (`arXiv:2401.17148`). All declarations live in `namespace Papers.arxiv_2401_17148` and are proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders.

The single statement-level discrepancy identified during formalization (the shifted rate-increment index range in the mean-field zero-range corollary) is documented in `## Formalization Notes` together with an explicit Lean counterexample and the amended theorem.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `CurvatureEntropy.lean` | §§1–2 | `adjointMatrix`, `relEntropy`, `IsCouplingMatrix`, `wassersteinDist`, `lipConst`, `wassersteinDist_eq_sSup_lip`, `wassersteinDist_eq_tvDistVec` |
| `SectionalCurvature.lean` | §§1–2 | `HasGeometricContraction`, `HasEntropicContraction`, `ollivierCurvature`, `HasNonnegSectionalCurvature` (Assumption 1), `IsGeneratingSet`, `lipConst_mulVec_le_ollivierCurvature` (Lemma 1(i)), `lipConst_log_adjointMatrix_mulVec_le` (Lemma 1(ii)) |
| `MainTheorem.lean` | §§1–2 | `entropicRatio`, `entropicContraction`, `optimizer_logEReal_eq` (Lemma 2), `limsup_entropicRatio_le` (Lemma 3), `hasEntropicContraction_of_hasGeometricContraction` (Theorem 1), `ollivierCurvature_le_entropicContraction`, `relEntropy_exp_smul_sub_one_le_exp` (Eq. (3), MLSI), `relEntropy_vecMul_exp_smul_le_maxRowTvDist` (Corollary 1) |
| `CTMCIntertwining.lean` | §3 | `exp_smul_apply_eq_zero_of_closed`, `exp_smul_mul_eq_on_closed`, `pushforwardCoupling`, `exp_smul_coupling_of_intertwine`, `gronwall_exp_smul_le`, `absorbGenerator`, `hittingTimeTail` |
| `BirthDeath.lean` | §3.1 | `BDPSite`, `bdpGenerator`, `bdpStationary`, `bdp_hasNonnegSectionalCurvature`, `bdpMaxDiff`, `bdp_relEntropy_le` (Corollary 2), `bdpMaxDiff_le_exp`, `bdp_relEntropy_le_exp`, `bdpMaxDiff_le_hittingTimeTail` |
| `ColoredExclusion.lean` | §3.2 | `cepGenerator`, `cepStationary`, `cep_isIrreducible`, `cepLaplacian`, `neg_cepLaplacian_posDef`, `cepKilledTail`, `cepKilledTail_eq_spectral`, `cep_hasNonnegSectionalCurvature`, `cep_relEntropy_le` (Corollary 3) |
| `GeneralizedInterchange.lean` | §3.3 | `swapLength`, `transpositionMetricSpace`, `gipGenerator`, `gipConductance`, `gipMeetingTail`, `gipMeetingTail_triangle`, `gipExp_hasNonnegSectionalCurvature`, `relEntropy_vecMul_gipExp_le` (Corollary 4), `gipSegmentRates`, `gipCompleteRates`, `gipComplete_hasEntropicContraction_exp` |
| `GlauberSetup.lean` | §3.4 | `GlauberSupport`, `glauberSupportDist`, `glauberCond`, `glauberMatrix` (Eq. (29)), `IsSingleCoordConnected`, `glauberMetricSpace`, `isGeneratingSet_glauberGenSet` |
| `GlauberDynamics.lean` | §3.4 | `HasGlauberWeakDep` (Eq. (30)), `glauberKappa` (Eq. (31)), `glauberKappa_nonneg`, `glauberMatrix_hasNonnegSectionalCurvature`, `glauberMatrix_hasGeometricContraction`, `glauberMatrix_hasEntropicContraction` (Corollary 5), `glauber_ising_two_witness` |
| `HighTempSpin.lean` | §3.4 | `symInteraction`, `spinGibbsDist` (Eq. (32)), `spinInfluence`, `spinMaxInfluence`, `glauberCond_spinGibbsDist`, `hasGlauberWeakDep_spinGibbsDist`, `highTempSpin_hasEntropicContraction_one_third`, `highTempSpin_hasEntropicContraction` (Corollary 6), `highTempSpin_nonVacuity_witness` |
| `ZeroRange.lean` | §3.5 | `ZRPConfig`, `zrpGenerator`, `zrpStationaryMeasure`, `adjointMatrix_zrpGenerator_stationaryMeasure`, `zrpCoupledGenerator`, `zrp_hasNonnegSectionalCurvature` (Lemma 4), `one_sub_ollivierCurvature_zrp_le` (Eq. (43)) |
| `ZeroRangeMeanField.lean` | §3.5 | `zrpMinRateIncrement`, `zrp_meanField_hasGeometricContraction`, `zrp_meanField_mlsi` (Corollary 7), `zrpLiteralDelta`, `zrp_literal_delta_counterexample`, `zrp_meanField_nonVacuity_witness` |

## Building

```bash
lake build
```
