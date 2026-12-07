# Formalization of Desvillettes (`arXiv:2401.02877`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Laurent Desvillettes, *Some remarks about the Link between the Fisher information and Landau
> or Landau-Fermi-Dirac entropy dissipation*, `arXiv:2401.02877` (v1, 5 January 2024).

All definitions, intermediate identities, propositions, theorems, and examples are formalized inside
`namespace Papers.arxiv_2401_02877` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2401.02877`, v1).

1. **Sign reversal in intermediate directional-temperature difference identity (Section 2, line 331)**
   - **Compiled source statement**: After multiplying `\eqref{prin1}` ($v_i \frac{\partial_j f}{f}(v) - v_j \frac{\partial_i f}{f}(v) = \int_{\mathbb{R}^3} f(w) q_{i,j}^f(v,w)\,dw$) by $v_i v_j f(v)$ and integrating over $\mathbb{R}^3$, the source writes
     $$I_i(f) - I_j(f) = \iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(v)\,f(w)\,v_i\,v_j\,q_{i,j}^f(v,w)\,dv\,dw.$$
   - **Note**: Integrating by parts on the left-hand side gives
     $$\int_{\mathbb{R}^3} \bigl(v_i^2 v_j \partial_j f(v) - v_i v_j^2 \partial_i f(v)\bigr)\,dv = -\int_{\mathbb{R}^3} v_i^2 f(v)\,dv + \int_{\mathbb{R}^3} v_j^2 f(v)\,dv = I_j(f) - I_i(f),$$
     which has the opposite sign from $I_i(f) - I_j(f)$ whenever $I_i(f) \neq I_j(f)$ (the analogous step in Section 4, line 597, writes $I_j(f) - I_i(f)$ with the correct sign). Because the next line takes the absolute value $|I_j(f) - I_i(f)|$, all subsequent inequalities in Theorem 1 are unaffected.
   - **Formalized repair and witness**: Proved with the exact sign $I_j(f) - I_i(f)$ in `Papers.arxiv_2401_02877.dirTemp_sub_eq_double_integral` (`LandauEstimate.lean`), together with the non-isotropic normalized Gaussian witness `Papers.arxiv_2401_02877.anisoGaussian_nonvacuity` (`LandauConservation.lean`) where $I_0(f) = 51/50 \neq 49/50 = I_1(f)$.

2. **Threshold constant $0.22$ in Section 3 application of Remark 1 (`\label{sec3}`, line 458)**
   - **Compiled source statement**: When applying Lemma 1 and Remark 1 to a normalized solution $f(t,\cdot) \in L^\infty([1,\infty); L^2_6(\mathbb{R}^3))$ of the hard-potential Landau equation, the source defines
     $$q := 0.22\,\|f\|_{L^\infty([1,\infty); L^2_6(\mathbb{R}^3))}^{-2}$$
     so that $D_\gamma(f(t,\cdot)) \le q$ implies the Remark 1 smallness condition $\|f(t,\cdot)\|_{L^2_6(\mathbb{R}^3)}^2 D_\gamma(f(t,\cdot)) \le 0.062$ (which comes from $\bigl(2\pi\sqrt{\pi} + \frac{\pi^2}{4}\bigr)\,\|f\|_{L^2_6(\mathbb{R}^3)}^2 D_\gamma(f) \le \frac{27}{32}$).
   - **Note**: For any uniform bound $C_\infty := \|f\|_{L^\infty([1,\infty); L^2_6(\mathbb{R}^3))} > 0$, choosing $q := 0.22\,C_\infty^{-2}$ only guarantees $\|f(t,\cdot)\|_{L^2_6(\mathbb{R}^3)}^2 D_\gamma(f(t,\cdot)) \le 0.22$, whereas Remark 1 requires the threshold
     $$\|f(t,\cdot)\|_{L^2_6(\mathbb{R}^3)}^2 D_\gamma(f(t,\cdot)) \le \frac{27 / 32}{2\pi\sqrt{\pi} + \pi^2 / 4} \approx 0.06202 < 0.22.$$
     Thus $D_\gamma(f(t,\cdot)) \le 0.22\,C_\infty^{-2}$ is too weak to trigger Remark 1 when $0.06203\,C_\infty^{-2} \le D_\gamma(f(t,\cdot)) \le 0.22\,C_\infty^{-2}$.
   - **Formalized repair and counterexample**: Verified in `Papers.arxiv_2401_02877.remark1_threshold_lt_022` and `Papers.arxiv_2401_02877.exists_remark1_threshold_exceeded_by_022` (`ExponentialDecay.lean`), and repaired in `Papers.arxiv_2401_02877.landau_exponential_decay_of_threshold` (`ExponentialDecay.lean`) by setting $q := 0.062\,\|f\|_{L^\infty([1,\infty); L^2_6(\mathbb{R}^3))}^{-2}$.

## Source & Attribution

- **Title**: *Some remarks about the Link between the Fisher information and Landau or
  Landau-Fermi-Dirac entropy dissipation*
- **Author**: Laurent Desvillettes
- **Source**: <https://arxiv.org/abs/2401.02877> (`arXiv:2401.02877v1`, v1, 5 January 2024;
  `arXiv math.AP`)
- **Public Domain Dedication**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>;
  legal code at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source work is dedicated to the public domain under CC0 1.0
  without warranties of any kind (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_02877/`,
  `Papers/arxiv_2401_02877.lean`, and `README.md` are an AI-generated formalization
  adapted from the preprint `arXiv:2401.02877` (v1). No endorsement by or affiliation with the
  original author is implied.

## Scope

- **Fully proved unconditional functional and ODE results**:
  - Formal conservation laws for mass, momentum, and kinetic energy (`\eqref{conserv}`,
    `\eqref{conserv_lfd}`) and formal entropy dissipation identities (`\eqref{mded}`) for both the
    Landau and Landau--Fermi--Dirac operators.
  - Theorem 1 (`\label{main}`, `\eqref{resth}`) and Remark 1: explicit threshold coercivity
    relating relative Fisher information $F_{\mathrm{rel}}(f)$ to the hard-potential Landau
    entropy dissipation $D_\gamma(f)$ ($\gamma \in [0, 1]$) without determinant terms.
  - Lemma 1 (`\label{l1}`, `\eqref{ll}`): explicit exponential decay for differential
    inequalities $-H' = D$ satisfying the threshold coercivity condition
    $D \le q \implies D \ge c_0 H$, along with time-shifted (`[t_0, \infty)`) and sharpness
    witnesses.
  - Galilean and temperature scaling reductions normalizing general
    positive-mass, finite-energy densities to unit mass, zero momentum, and energy $3$, with
    exact scaling identities for relative entropy, relative Fisher information, and Landau
    entropy dissipation.
  - Proposition 2 (`\label{main2}`, `\eqref{rlfd_LFD}`) and Remark 3 (`\eqref{bel}`--`\eqref{bel4}`):
    uniform-in-$\varepsilon$ threshold coercivity relating the quantum Fisher-type functional to
    the hard-potential Landau--Fermi--Dirac entropy dissipation $D_{\gamma,\mathrm{LFD}}(f)$ under
    the Pauli exclusion bound $1 - \varepsilon f(v) \ge \kappa_0 > 0$.
  - Intended-domain non-vacuity checks constructing explicit normalized anisotropic Gaussian
    densities satisfying every hypothesis of Theorem 1 and Proposition 2 with strictly positive
    entropy dissipation.
- **Conditional external PDE/functional-inequality inputs in Sections 3 and 4**:
  - In `landau_exponential_decay_of_threshold` (Section 3) and
    `lfd_exponential_decay_of_threshold` (Section 4), cited external results from the literature
    are passed as explicit hypotheses: strong solutions and uniform weighted-norm bounds from
    Desvillettes--Villani (2000) and Alonso--Bagland--Desvillettes--Lods (2021), Gross's
    logarithmic Sobolev inequality (1975), the Fermi--Dirac Csiszár--Kullback inequality of
    Lu--Wennberg (2003), and the Fermi--Dirac logarithmic Sobolev inequality of
    Carrillo--Laurençot--Rosado (2009).
- **Formalization notes and repairs**:
  - See `## Formalization Notes` for two minor sign/constant discrepancies in `arXiv:2401.02877` v1
    ($I_i - I_j$ vs. $I_j - I_i$ in Section 2 and $0.22$ vs. $0.062$ in Section 3), together with
    explicit Lean counterexamples and amended theorem statements.

## Section-to-Module Map

| Paper Location (`arXiv:2401.02877` v1) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2 (`\eqref{operator}`--`\eqref{ii}`, `\eqref{rot}`, `\eqref{qij}`, `\eqref{operatorLFD}`, `\eqref{qijlfd}`) | [`Defs.lean`](Papers/arxiv_2401_02877/Defs.lean) | `orthProjPerp`, `IsNormalizedDensity`, `dirTemp`, `exists_linearIsometryEquiv_offDiag_cov_eq_zero`, `weightedLpNorm`, `relFisherInfo`, `landauOperator`, `landauDissipation`, `lfdOperator`, `lfdDissipation`, `lfdFisherFunctional` |
| Section 2 & Section 4 (`\eqref{aa2}`, `\eqref{aa3}`, `\eqref{aa4}`) | [`KernelCalculus.lean`](Papers/arxiv_2401_02877/KernelCalculus.lean) | `integral_sum_fderiv_mul_eq_neg_inner_grad`, `integral_mul_norm_sub_rpow_neg_le`, `integral_one_add_norm_sq_rpow_neg_two`, `integral_one_add_norm_sq_rpow_neg_six` |
| Section 3, Lemma 1 (`\label{l1}`, `\eqref{ll}`) | [`DecayLemma.lean`](Papers/arxiv_2401_02877/DecayLemma.lean) | `exp_decay_of_threshold_dissipation`, `exp_decay_of_threshold_dissipation_shift`, `exists_two_phase_threshold_decay_witness`, `exists_polynomial_decay_without_threshold` |
| Sections 1–2, Theorem 1 (`\label{main}`, `\eqref{resth}`) & Remark 1 | [`LandauEstimate.lean`](Papers/arxiv_2401_02877/LandauEstimate.lean) | `integral_mul_landauCrossTerm`, `integral_coord_mul_landauCrossTerm`, `half_le_dirTemp_of_le`, `relFisherInfo_le_landauDissipation`, `relFisherInfo_le_weightedLp_two_six` |
| Section 1 (`\eqref{conserv}`, `\eqref{mded}`) & Section 2 non-vacuity | [`LandauConservation.lean`](Papers/arxiv_2401_02877/LandauConservation.lean) | `integral_landauOperator_eq_zero`, `integral_coord_mul_landauOperator_eq_zero`, `integral_half_norm_sq_mul_landauOperator_eq_zero`, `neg_integral_landauOperator_mul_log_eq_landauDissipation`, `anisoGaussian_nonvacuity` |
| Section 4 (`\eqref{aa4}`, `\eqref{prin1lfd}`--`\eqref{rew_lfd}`, `\eqref{conddplfd}`) | [`LfdKernelBounds.lean`](Papers/arxiv_2401_02877/LfdKernelBounds.lean) | `lfdSigmaKernel_le`, `integral_mul_lfdCrossTerm`, `integral_coord_mul_lfdCrossTerm`, `lfd_half_le_dirTemp_of_le` |
| Section 4, Proposition 2 (`\label{main2}`, `\eqref{rlfd_LFD}`) | [`LfdEstimate.lean`](Papers/arxiv_2401_02877/LfdEstimate.lean) | `lfdLogMoment_eq_double_integral`, `abs_lfdLogMoment_le`, `integral_coord_lfdFisher_le`, `lfdFisherFunctional_le_lfdDissipation` |
| Section 4 (`\eqref{conserv_lfd}`, `\eqref{mded}`) & non-vacuity | [`LfdConservation.lean`](Papers/arxiv_2401_02877/LfdConservation.lean) | `integral_lfdOperator_eq_zero`, `integral_coord_mul_lfdOperator_eq_zero`, `integral_half_norm_sq_mul_lfdOperator_eq_zero`, `neg_integral_lfdOperator_mul_log_div_eq_lfdDissipation`, `lfd_anisoGaussian_nonvacuity` |
| Section 3 | [`ExponentialDecay.lean`](Papers/arxiv_2401_02877/ExponentialDecay.lean) | `standardMaxwellian`, `relEntropyLandau`, `landau_exponential_decay_of_threshold`, `isNormalizedDensity_galileanNormalizedDensity`, `relFisherInfo_galileanNormalizedDensity`, `landauDissipation_galileanNormalizedDensity` |
| Section 4 (`\label{sec4}`, `\eqref{bel}`--`\eqref{bel4}`) | [`LfdExponentialDecay.lean`](Papers/arxiv_2401_02877/LfdExponentialDecay.lean) | `lfdFisherFunctional_le_of_weightedLp_two_six`, `lfdFisherFunctional_shifted_eq`, `lfd_coercivity_step_bel3`, `lfd_relEntropy_le_dissipation_bel4`, `lfd_exponential_decay_of_threshold` |
| Root export module | [`../arxiv-2401.02877.lean`](Papers/arxiv_2401_02877/) | Re-exports all modules above |
