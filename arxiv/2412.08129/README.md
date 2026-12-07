# An Analysis of RPA Decoding of Reed-Muller Codes Over the BSC (`arXiv:2412.08129v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of V. Arvind Rameshwar and V. Lalitha,
*An Analysis of RPA Decoding of Reed-Muller Codes Over the BSC* (`arXiv:2412.08129v2`), proving
every formalizable definition, lemma, proposition, theorem, and corollary in the compiled source
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Formalization Notes

All findings below pertain strictly to the compiled TeX source of `arXiv:2412.08129v2`.

### 1. Omitted $2^{-2r}$ prefactor and exponent monotonicity in `higher-subspaces.tex:175-206`

- **Source location (`arXiv:2412.08129v2`)**: `higher-subspaces.tex`,
  lines 175–206 (`\label{cor:error-high}` and its proof, referencing Eq. (17) / `\label{eq:temp-higher}`
  from `main-result.tex` lines 68–75).
- **Note**:
  1. When substituting $k = r - 1$ into the exponent of Theorem `\label{thm:rpa-error-high}`
     (`main-result.tex:73`, `higher-subspaces.tex:165`), the factor
     $2^{-r - 1 - k} = 2^{-r - 1 - (r - 1)} = 2^{-2r}$ is omitted in both printed displays of
     `\label{cor:error-high}` (`higher-subspaces.tex:179` and `184`), leaving $-\ln((1 - p)/p) \cdot N \varepsilon^2$
     and $-\frac{\delta \log_2(e)}{16} \ln\left(\frac{1-p}{p}\right) 2^m (1 - 2p)^{2^{r+1}}$
     instead of scaling those exponential terms by $2^{-2r}$ (and using $(1 - 2p)^{2^r}$ from
     $\eta(p^{(r-2)}) = \frac{1}{2}(1 - 2p)^{2^{r-1}}$). Because the block-error probability of
     RPA decoding on $\mathrm{RM}(m, r)$ is bounded below by the probability of transmitting a
     minimum-weight codeword of weight $2^{m - r}$, namely $p^{2^{m - r}} (1 - p)^{2^m - 2^{m - r}}$,
     any upper bound whose exponent scales as $p^{\Theta(2^m \varepsilon^2)}$ without the
     $2^{-2r}$ factor falls below the minimum-weight singleton error probability for small $p$.
  2. In the proof (`higher-subspaces.tex:188-193`), the exponent factor
     $$\theta(k) := -\ln\!\left(\frac{1 - p^{(r - k - 1)}}{p^{(r - k - 1)}}\right) \cdot 2^{-r - 1 - k}$$
     is described as decreasing in $k \in [1, r - 1]$ (because the negative log-odds factor is
     negative and the two factors decrease individually). Because a product of a negative decreasing
     function and a positive decreasing function is increasing rather than decreasing, $\theta(k)$
     actually increases in $k$ (for instance at $r = 3$, $p = 1/100$, from $k = 1$ to $k = 2$), so
     the exponent magnitude $|\theta(k)|$ is minimized rather than maximized at $k = r - 1$ (which
     nevertheless yields the bound after restoring $2^{-2r}$).
- **Lean counterexamples (`Papers/arxiv_2412_08129/Errata.lean`)**:
  - `rpaCodeErrorProb_ge_minDist_singleton`: proves
    $p^{2^{m - r}} (1 - p)^{2^m - 2^{m - r}} \le P_{\mathrm{err}}(\mathrm{RM}(m, r))$ for all
    $1 \le k$, $1 \le r \le m$, $k \mid r - 1$, and $M_{\mathrm{iter}}$.
  - `counterexample_cor_error_high_first_display`: on `rmCode 4 3` ($m = 4, r = 3, k = 2$) with
    $p = 2^{-30} \in (0, 1/2)$ and $\varepsilon = 7/16 \in (0, \eta(p^{(1)}))$, proves
    `corErrorHighClaimedBound p 4 3 ε < rpaCodeErrorProb 4 3 2 M_iter p` for every $M_{\mathrm{iter}} \ge 1$.
  - `counterexample_cor_error_high_second_display`: on `rmCode 6 5` ($m = 6, r = 5, k = 4$) with
    $p = 2^{-200} \in (0, 1/2)$ and $\delta = 3/4 \in (0, 1)$, proves
    `2 ^ rhoBarClaimed p 6 5 δ < rpaCodeErrorProb 6 5 4 M_iter p` for every $M_{\mathrm{iter}} \ge 1$.
  - `counterexample_cor_error_high_minDist_eight`: on `rmCode 8 5` ($m = 8, r = 5, k = 4$,
    minimum Hamming distance $8$) with $p = 2^{-200}$ and $\delta = 3/4$, proves
    `2 ^ rhoBarClaimed p 8 5 δ < rpaCodeErrorProb 8 5 4 M_iter p` for every $M_{\mathrm{iter}} \ge 1$.
  - `thetaExp_not_antitone`: proves `thetaExp (1 / 100) 3 1 < thetaExp (1 / 100) 3 2` and
    `¬AntitoneOn (thetaExp (1 / 100) 3) (Set.Icc 1 (3 - 1))`.
- **Amended statements (`Papers/arxiv_2412_08129/Errata.lean`)**:
  - `cor_error_high_repaired`: retains the $2^{-2r}$ factor inside the exponential, proving
    $$P_{\mathrm{err}}(\mathrm{RM}(m, r)) \le (2^m)^3 \cdot 2^{(m - r + 2)(r - 1) + 6} \exp\!\left(-\ln\!\left(\frac{1 - p}{p}\right) 2^{-2r} \cdot 2^m \varepsilon^2\right)$$
    for all $2 \le r \le m$, $1 \le M_{\mathrm{iter}}$, $p \in (0, 1/2)$, and $0 < \varepsilon < \eta(p^{(r - 2)})$.
  - `cor_error_high_rhoBar_repaired`: proves $P_{\mathrm{err}}(\mathrm{RM}(m, r)) \le 2^{\overline{\rho}_m^{\mathrm{rep}}(r, \delta)}$ with the amended exponent $\overline{\rho}_m^{\mathrm{rep}}(r, \delta)$ containing $2^{m - 2r - 2} (1 - 2p)^{2^r}$.
  - `cor_error_high_tendsto_zero`: confirms that the asymptotic conclusion of Section VI
    (`higher-subspaces.tex:228`) still holds under the amended bound for all order sequences
    eventually satisfying $2 \le r_m \le \log_2(\bar{c} m)$ with $0 < \bar{c} < c(p)$.

## Source & Attribution

- **Title**: *An Analysis of RPA Decoding of Reed-Muller Codes Over the BSC*
- **Author(s)**: V. Arvind Rameshwar, V. Lalitha
- **Copyright**: Copyright © 2025 V. Arvind Rameshwar, V. Lalitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08129 (`arXiv:2412.08129v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All definitions, algorithms, lemmas, propositions, theorems, and corollaries across
  Sections II–VI of `arXiv:2412.08129v2` are formalized on canonical Reed–Muller code, subspace,
  product-Bernoulli BSC, discrete memoryless channel, and bounded-differences carriers. In
  Section VI, `cor:error-high` (the $k = r - 1$ specialization in `higher-subspaces.tex:175-206`)
  omits an exponential $2^{-2r}$ prefactor and relies on an imprecise monotonicity claim for
  $\theta(k)$; see `## Formalization Notes` and `Papers/arxiv_2412_08129/Errata.lean` for concrete
  counterexamples and the repaired finite-length and asymptotic bounds.

## Section-to-Module Map

| Paper section / source file | Lean 4 module | Key declarations |
|:--- |:--- |:--- |
| Sec. II (`Preliminaries.tex`: RM codes, RPA & aggregation algorithms) | `Papers/arxiv_2412_08129/Defs.lean`, `SecondOrderAggregation.lean` | `rmCode`, `bscMeasure`, `map_bscMeasure_eq_dmcExtend`, `kSubspaces`, `nSubspaces`, `subspaceProj`, `subspaceProj_mem_rmCode`, `mlDecode`, `aggCount`, `aggFlip`, `aggStep`, `rpaDecode`, `rpaCodeErrorProb_eq_zero`, `finrank_rmCode`, `hammingMinDist_rmCode` |
| Sec. III (`main-result.tex`: `thm:rpaerror`, `cor:logr`) | `Papers/arxiv_2412_08129/HigherOrderOneDim.lean` | `thm_rpaerror`, `thm_rpaerror_closed`, `rhoBound`, `rpaCodeErrorProb_le_two_rpow_rhoBound`, `cor_logr`, `cor_logr_natLog`, `tendsto_rpaCodeErrorProb_fixed_order`, `rmRate`, `tendsto_rmRate_zero` |
| Sec. III (`main-result.tex`: `cor:decodingradius`, Dumer comparison) | `Papers/arxiv_2412_08129/DecodingRadius.lean` | `gammaDecode`, `tendsto_gammaDecode_zero`, `eq_tempradius`, `cor_decodingradius_bsc_le`, `cor_decodingradius_bsc`, `rpaWeightErrorProb`, `rpaWeightErrorProb_eq_zero`, `cor_decodingradius`, `gammaDecode_gt_dumer` |
| Sec. III (`main-result.tex`: `thm:rpa-error-high`) | `Papers/arxiv_2412_08129/HigherDimSubspaces.lean` | `cParam`, `cParam_pos`, `thm_rpa_error_high_zero`, `thm_rpa_error_high` |
| Sec. IV.A (`second-order.tex`: FHT / ML decoding on $\mathrm{RM}(m - 1, 1)$) | `Papers/arxiv_2412_08129/FirstOrderFHT.lean` | `boolInner_eq_one_sub_two_mul_boolDist`, `lem_decodezero`, `lem_decodenotzero`, `thm_decode1`, `prop_decode2` |
| Sec. IV.B (`second-order.tex`: aggregation, one- & two-iteration bounds) | `Papers/arxiv_2412_08129/SecondOrderAggregation.lean` | `goodEvent1`, `phiBar1`, `phiBarInfty1`, `lem_flip`, `prop_flip`, `thm_agg`, `cor_agg`, `rpaStep_eq_zero_of_hammingNorm_lt`, `lem_agg2` |
| Sec. V (`higher-order.tex`: 1D projection-aggregation tree & recursion) | `Papers/arxiv_2412_08129/FirstOrderFHT.lean`, `HigherOrderOneDim.lean` | `projDim`, `SubspacePath`, `iteratedProj`, `lem_ptree`, `goodEventOneDim`, `eq_tempagg`, `thm_Gr`, `eq_G1` |
| Sec. VI (`higher-subspaces.tex`: $k$-dim tree, Raginsky–Sason, $k = r - 1$) | `PaperLib/.../BernoulliBoundedDifferences.lean`, `FirstOrderFHT.lean`, `SubspaceConcentration.lean`, `HigherDimSubspaces.lean`, `Errata.lean` | `HasBoundedDifferences.measureReal_abs_sub_integral_gt_le_raginskySason`, `lem_ptree_high`, `lem_decode1_higher`, `thm_rag`, `lem_conc`, `thm_agg_high`, `thm_Gr_high`, `cor_error_high_repaired`, `cor_error_high_rhoBar_repaired`, `cor_error_high_tendsto_zero` |
| Sec. VI formalization notes (`higher-subspaces.tex:175-206`, `cor:error-high`) | `Papers/arxiv_2412_08129/Errata.lean` | `rpaCodeErrorProb_ge_minDist_singleton`, `counterexample_cor_error_high_first_display`, `counterexample_cor_error_high_second_display`, `counterexample_cor_error_high_minDist_eight`, `thetaExp_not_antitone` |

## Upstream Reusable Additions

- `PaperLib/Probability/Concentration/BernoulliBoundedDifferences.lean`: general
  theorem-independent heterogeneous Kearns–Saul sub-Gaussian MGF bounds (`≤ kearnsSaulConst q`)
  and homogeneous Raginsky–Sason concentration inequalities on product Bernoulli spaces
  (including the sharp constant `kearnsSaulConst_le_one_div_eight`).
