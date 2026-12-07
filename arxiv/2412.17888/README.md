# Stability Bounds for the Unfolded Forward-Backward Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Emilie Chouzenoux, Cécile Della Valle, and Jean-Christophe Pesquet
- **Publication**: *Journal of Mathematical Imaging and Vision*, 67(48), 2025 (DOI: `10.1007/s10851-025-01258-6`)
- **arXiv**: `arXiv:2412.17888v2` (`sn-article.tex`)
- **Umbrella module**: `Papers.arxiv_2412_17888` (`Papers/arxiv_2412_17888.lean`)

## Formalization Notes

The notes below record a statement discrepancy encountered while formalizing E. Chouzenoux, C. Della
Valle, and J.-C. Pesquet, *Stability Bounds for the Unfolded Forward-Backward Algorithm*, *Journal
of Mathematical Imaging and Vision* 67(48), 2025 (`arXiv:2412.17888`, `sn-article.tex`).

---

### 1. Stationary Leakage Implication in Appendix B (`sn-article.tex:2123–2132`)

#### Source Location

Appendix B (*Stationary case*), `sn-article.tex`, lines 2123–2132 (`arXiv:2412.17888`):

> Then, it follows from `\eqref{e:looserLipb}` that necessary conditions for $\theta_m/2^{m-1} = 1$
> are
> $$(\forall p)\quad \begin{cases}
> |\beta_p| \le 1\\
> \displaystyle\varpi_p \Bigl(\frac{\lambda}{1+\lambda\chi}\Bigr)^2
>   \Bigl(\sum_{j=0}^{m-1}\beta_p^j \eta^{m-j-1}\Bigr)^2 + \eta^{2m} \le 1
>   \quad \Rightarrow \eta < 1\;.
> \end{cases}$$

#### Mathematical Analysis

From the lower bound in Corollary `\eqref{e:looserLipb}`, $\theta_m / 2^{m-1} \le 1$ indeed implies
both $|\beta_p| \le 1$ and
$$\varpi_p \Bigl(\frac{\lambda}{1+\lambda\chi}\Bigr)^2
  \Bigl(\sum_{j=0}^{m-1}\beta_p^j \eta^{m-j-1}\Bigr)^2 + \eta^{2m} \le 1$$
for every eigenmode $p$, which unconditionally gives $|\eta| \le 1$ whenever the index set is
nonempty (`UnfoldedFB.stat_necessary_conditions` and `UnfoldedFB.erratum1_weak_eta_le_one`).

However, the displayed implication $\Rightarrow \eta < 1$ on line 2130 does not follow from those
two inequalities alone when the number of layers $m \ge 2$ is **even**. Specifically, if an
eigenmode satisfies $\beta_p = -1$ (which obeys $|\beta_p| \le 1$, e.g. for $\chi = 0$ and
$\lambda(\beta_{T,p} + \beta_{D_0,p}) = 2$) and $\eta = 1$, then for every even $m = 2k$ the
alternating geometric sum vanishes identically:
$$\sum_{j=0}^{2k-1} (-1)^j \cdot 1^{2k - j - 1} = \sum_{j=0}^{2k-1} (-1)^j = 0.$$
Consequently, the left-hand side of line 2130 evaluates to $0 + 1^{2m} = 1 \le 1$ despite $\eta = 1$.

#### Counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$

`UnfoldedFB.erratum1_line2130_counterexample` (`Papers/arxiv_2412_17888/StationaryAndWitnesses.lean`)
exhibits this phenomenon on the infinite-dimensional real Hilbert space
$H = \ell^2(\mathbb{N}, \mathbb{R})$ with its canonical orthonormal basis `HilbertBasis.stdL2Basis`,
satisfying all standing assumptions of the paper:

- bounded linear operators $T = \mathrm{id}_H$ and $D_0 = 0$, diagonalized in `stdL2Basis` with
  $\beta_{T,p} = 1$ and $\beta_{D_0,p} = 0$;
- unit positive weights $\varpi_p = 1$, proper lower semicontinuous convex penalty
  $g_0 = \|\cdot\| \in \Gamma_0(H)$, and positive parameters $\lambda = 2$, $\mu = 1$,
  $\overline{\chi} = 0$, $\eta = 1$, $m = 2$;
- stationary multiplier $\beta_p = 1 - 2(1 + 0) = -1$, satisfying $|\beta_p| = 1 \le 1$ and
  $\varpi_p (\frac{\lambda}{1+\lambda\chi})^2 (\sum_{j=0}^1 \beta_p^j \eta^{1-j})^2 + \eta^4
  = 1 \cdot 4 \cdot (1 - 1)^2 + 1 = 1 \le 1$ for every $p \in \mathbb{N}$, while $\neg(\eta < 1)$.

#### Amended Statements

Both natural repairs are proved in `Papers/arxiv_2412_17888/StationaryAndWitnesses.lean`:

1. **Odd layer counts (`UnfoldedFB.erratum1_repair_odd_m`)**: When $m$ is odd (`Odd m`), the real
   polynomial $\sum_{j=0}^{m-1} \beta^j$ has no real roots, so for $\varpi_p > 0$, $\lambda > 0$, and
   $\chi \ge 0$, the displayed inequality on line 2130 at any mode $p$ strictly implies $|\eta| < 1$
   (and hence $\eta < 1$).
2. **Direct consequence of $\theta_m / 2^{m-1} \le 1$ for all $m \ge 1$
   (`UnfoldedFB.erratum1_repair_theta_le_one`)**: Although the looser lower bound
   `\eqref{e:looserLipb}` loses the intermediate diagonal terms $a_{n,n}$, the full recursive bound
   $\theta_m / 2^{m-1} \le 1$ (including $\theta_m / 2^{m-1} = 1$) does imply $|\eta| < 1$ (and
   $\eta < 1$) for **every** $m \ge 1$ (even or odd), because $|\eta| \ge 1$ forces
   $\sqrt{a_{i,n}} \ge 1$ for all $1 \le i \le n$ and $\sqrt{a_{n,n}} \ge
   \sqrt{\varpi_{p_0}(\frac{\lambda}{1+\lambda\chi})^2 + \eta^2} > 1$, yielding
   $\theta_m > 2^{m-1}$.

## Source & Attribution

- **Title**: *Stability Bounds for the Unfolded Forward-Backward Algorithm*
- **Author(s)**: Emilie Chouzenoux, Cecile Della Valle, Jean-Christophe Pesquet
- **Copyright**: Copyright © 2025 Emilie Chouzenoux, Cecile Della Valle, Jean-Christophe Pesquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17888 (`arXiv:2412.17888`); DOI: https://doi.org/10.1007/s10851-025-01258-6; Journal of Mathematical Imaging and Vision, 67 (48), 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical theory of *Stability Bounds for the Unfolded
Forward-Backward Algorithm* (`arXiv:2412.17888`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without megatheorems or open-conjecture hypotheses.

- **Covered**: All mathematical definitions, operator identities, lemmas, propositions, corollaries,
  and appendix derivations across Sections 1–4, the spectral weight construction of Section 5
  (`\eqref{e:defnormwex}`), Appendix A, and Appendix B, formulated
  on arbitrary real Hilbert spaces $X, Y, Z$ with joint orthonormal eigenbases `HilbertBasis ι ℝ X`
  and genuine weighted Hilbert spaces `HilbertBasis.WeightedScale`.
- **Empirical plots in Section 5**: Section 5 (*Numerical illustrations*) illustrates the analytical
  bounds $\theta_m / 2^{m-1}$, $\overline{\theta}_m / 2^{m-1}$, and $\widehat{\theta}_m / 2^{m-1}$
  via numerical heatmaps and curves on $256 \times 256$ discrete blur/gradient examples (Figures
  2–7). The analytical weight formula $\varpi_p = \beta_{T,p}^2 + \epsilon$ (`\eqref{e:defnormwex}`)
  and all stability inequalities evaluated in Section 5 are formalized and jointly instantiated on
  both $\ell^2(\mathbb{N}, \mathbb{R})$ (`UnfoldedFB.stdL2_infiniteDim_witness`) and
  `EuclideanSpace ℝ (Fin 4)` (`UnfoldedFB.euclidean4_averaged_and_leakage_witness`); empirical
  image-plot generation is outside formal scope.
- **Discrepancy note**: One statement discrepancy in Appendix B (`sn-article.tex:2130`, even-$m$
  cancellation in the geometric bias sum at $\beta_p = -1, \eta = 1$) is documented with a
  counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ and two adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Section 1: Inverse problem, variational objective, Algorithm 1, strong-convexity rescaling | `Papers/arxiv_2412_17888/ModelAndNotation.lean` | `UnfoldedFB.tikhonovObj`, `UnfoldedFB.varProblemObj`, `UnfoldedFB.hasGradientAt_tikhonovObj`, `UnfoldedFB.gradient_tikhonovObj`, `UnfoldedFB.tikhonovGradStep_eq_unfoldedRawStep`, `UnfoldedFB.rescaledProxOp`, `UnfoldedFB.rescaledStateOp`, `UnfoldedFB.rescaledBiasOp`, `UnfoldedFB.unfoldedRawNet_eq_unfoldedRescaledNet` |
| Section 2: Averaged, firmly nonexpansive, and proximity operators | `Papers/arxiv_2412_17888/ModelAndNotation.lean` | `UnfoldedFB.isAveraged_iff_norm_sub_sq_add_div_le`, `UnfoldedFB.isAveraged_of_lipschitzWith_lt_one`, `UnfoldedFB.isFirmlyNonexpansive_proximalOp_and_sub` |
| Section 3: Leaky virtual neural network and multilayer block slices | `Papers/arxiv_2412_17888/ModelAndNotation.lean` | `UnfoldedFB.vnnBlockOp`, `UnfoldedFB.vnnNonlinOp`, `UnfoldedFB.vnnLayer`, `UnfoldedFB.rangeProdW`, `UnfoldedFB.leakageBiasOp`, `UnfoldedFB.linSlice_vnnBlockOp_eq`, `UnfoldedFB.unfoldedLeakageNet`, `UnfoldedFB.vnnLayer_fst_eq_unfoldedLeakageNet`, `UnfoldedFB.vnnLayer_snd_eq_etaProd_smul`, `UnfoldedFB.unfoldedLeakageNet_eq_rescaled_of_eta_eq_one`, `UnfoldedFB.remark3_1_inexact_step_identity` |
| Section 4.1: Joint eigenbasis diagonalization and spectral multipliers | `Papers/arxiv_2412_17888/SpectralVirtualNetwork.lean` | `UnfoldedFB.eigBeta`, `UnfoldedFB.eigBetaProd`, `UnfoldedFB.eigTildeBeta`, `UnfoldedFB.rescaledStateOp_eig`, `UnfoldedFB.rangeProdW_rescaled_eig`, `UnfoldedFB.leakageBiasOp_rescaled_eig` |
| Section 4.2 & Appendix A: Virtual network Lipschitz, looser bounds, $\alpha$-averagedness, and leakage necessity | `Papers/arxiv_2412_17888/SpectralVirtualNetwork.lean` | `UnfoldedFB.prop_oldres_lipschitz`, `UnfoldedFB.prop_oldres_averaged`, `UnfoldedFB.vnnSpectralA`, `UnfoldedFB.vnnSpectralTheta`, `UnfoldedFB.vnnSpectralB`, `UnfoldedFB.norm_linSlice_vnnWeighted_eq`, `UnfoldedFB.norm_linSlice_vnnUnweighted_eq`, `UnfoldedFB.prop_lipVNN_bias_weighted`, `UnfoldedFB.prop_lipVNN_bias_unweighted`, `UnfoldedFB.cor_looserLipb`, `UnfoldedFB.prop_ab_bias_relaxed`, `UnfoldedFB.prop_ab_bias`, `UnfoldedFB.prop_leakage_not_nonexpansive` |
| Section 4.3: Direct output Lipschitz bounds | `Papers/arxiv_2412_17888/SpectralVirtualNetwork.lean` | `UnfoldedFB.direct_fst_norm_sub_sq_le`, `UnfoldedFB.direct_fst_fixed_init_le`, `UnfoldedFB.abs_etaProd_le_theta_div`, `UnfoldedFB.direct_fst_bias_init_le` |
| Section 4.4 & 4.4.1: Product seminorm and $(x_0, b_0) \mapsto x_m$ stability | `Papers/arxiv_2412_17888/SeminormAndSISO.lean` | `UnfoldedFB.vnnSeminorm`, `UnfoldedFB.vnnOpSeminorm`, `UnfoldedFB.vnnOpSeminorm_eq_sSup_sphere`, `UnfoldedFB.vnnSpectralABar`, `UnfoldedFB.vnnProjTheta`, `UnfoldedFB.norm_linSlice_vnnWeighted_proj_eq`, `UnfoldedFB.prop_lipVNN_proj`, `UnfoldedFB.vnnProjTheta_le_vnnSpectralTheta` |
| Section 4.4.2: Single-input single-output (SISO) network and pre-filter monotonicity | `Papers/arxiv_2412_17888/SeminormAndSISO.lean` | `UnfoldedFB.vnnSpectralAHat`, `UnfoldedFB.vnnSpectralAHatTerm`, `UnfoldedFB.vnnHatTheta`, `UnfoldedFB.vnnHatThetaTerm`, `UnfoldedFB.sisoLinStep`, `UnfoldedFB.cascadedLayer_siso_eq_unfoldedLeakageNet`, `UnfoldedFB.norm_linSlice_siso_eq`, `UnfoldedFB.prop_lipVNN_proj2`, `UnfoldedFB.prop_influencephi`, `UnfoldedFB.vnnHatThetaTerm_zero_le_one` |
| Section 5 & Appendix B: Stationary case, quadratic root intervals, discrepancy witness, and concrete Hilbert-space instantiations | `Papers/arxiv_2412_17888/StationaryAndWitnesses.lean` | `UnfoldedFB.statEigBeta`, `UnfoldedFB.eigTildeBeta_stationary`, `UnfoldedFB.stat_necessary_conditions`, `UnfoldedFB.abs_statEigBeta_le_one_iff`, `UnfoldedFB.stat_sufcond_one_lipschitz`, `UnfoldedFB.stat_sufcond_iff`, `UnfoldedFB.stat_sufcond_chi_zero_iff`, `UnfoldedFB.statLambdaLo`, `UnfoldedFB.statLambdaHi`, `UnfoldedFB.stat_chi_zero_quadratic_iff`, `UnfoldedFB.stat_chi_zero_eta_bound_iff`, `UnfoldedFB.stat_chi_zero_sup_lo_le_inf_hi`, `UnfoldedFB.erratum1_line2130_counterexample`, `UnfoldedFB.erratum1_repair_odd_m`, `UnfoldedFB.erratum1_repair_theta_le_one`, `UnfoldedFB.stdL2_infiniteDim_witness`, `UnfoldedFB.euclidean4_averaged_and_leakage_witness` |
