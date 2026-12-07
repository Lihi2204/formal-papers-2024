# Probability Tools for Sequential Random Projection

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yingru Li, *Probability Tools for Sequential Random Projection* (`arXiv:2402.14026`).

## Formalization Notes

1. **Time-varying mixing distributions at stopping times (Lemma 3, Appendix A):**
   The second part of Lemma 3 in `arXiv:2402.14026` states that $\mathbb{E}[\bar{M}_\tau] \le 1$ for a bounded stopping time $\tau \ge 1$ when $\bar{M}_t = \int M_t(\theta)\,dh_t(\theta)$ is formed from a time-varying sequence of mixing probability measures $(h_t)_{t \ge 1}$. When $h_t$ varies with $t$, $(\bar{M}_t)_{t \ge 1}$ need not remain a supermartingale and optional stopping can fail: on a two-point space with a unit-mean nonnegative martingale family $(M_t(\theta))_{t \ge 0}$, a deterministic sequence $(h_t)$, and a bounded stopping time $1 \le \tau \le 2$, one can obtain $\mathbb{E}[\bar{M}_\tau] = 2 > 1$ (formalized in `MeasureTheory.exists_time_varying_mixture_stoppedValue_gt_one` and `Papers.arxiv_2402_14026.time_varying_mixture_stopped_counterexample`). Specializing $(h_t)$ to a time-invariant mixing probability measure $h$ restores $\mathbb{E}[\bar{M}_\tau \mathbf{1}_{\{\tau < \infty\}}] \le 1$ (`Papers.arxiv_2402_14026.mixture_stopped_expectation_le_one`).

2. **Time-varying threshold sequence $(L_t)_{t \ge 1}$ in the anytime self-normalized bound (Theorem 2, Section 3.1):**
   Theorem 2 in `arXiv:2402.14026` states the time-uniform self-normalized inequality
   $$
   \mathbb{P}\!\left(\forall t \ge 1,\; |A_t| \le \sqrt{2(B_t^2 + L_t)\log\!\left(\frac{1}{\delta}\frac{\sqrt{B_t^2 + L_t}}{\sqrt{L_t}}\right)}\right) \ge 1 - \delta
   $$
   for an arbitrary sequence of positive numbers $(L_t)_{t \ge 1}$. Because the Gaussian-mixture proof integrates against a single time-invariant mixing law $\mathcal{N}(0, L^{-1})$, replacing a constant $L > 0$ by a growing sequence $(L_t)_{t \ge 1}$ causes the bound to fail: for a standard Gaussian random walk $A_t = \sum_{i=1}^t Z_i$ with $B_t = \sqrt{t}$ and $L_t = t$, the boundary grows as $\sqrt{4 t \log(\sqrt{2}/\delta)}$ while $\limsup_{t \to \infty} |A_t| / \sqrt{2 t \log \log t} = 1$ almost surely, so the event holds with probability $0 < 1 - \delta$ for every $\delta \in (0, 1)$ (formalized in `ProbabilityTheory.exists_time_varying_L_violates_anytime_selfNorm` and `Papers.arxiv_2402_14026.time_varying_L_anytime_bound_counterexample`). Specializing $(L_t)_{t \ge 1}$ to a constant $L > 0$ (`Papers.arxiv_2402_14026.anytime_self_normalized_bound` and `Papers.arxiv_2402_14026.anytime_self_normalized_bound_sqrt`) yields the valid bound used in Theorem 1, where $L_T = 2 c_0 (1 + \varepsilon) x_0^4 / M$ is fixed across $t \in \{1, \dots, T\}$.

## Source & Attribution

- **Title**: *Probability Tools for Sequential Random Projection*
- **Author(s)**: Yingru Li
- **Copyright**: Copyright © 2024 Yingru Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14026 (`arXiv:2402.14026v3`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate claims, lemmas, examples, remarks, and theorems from `arXiv:2402.14026` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Probabilistic formalism** (`sections/tools.tex`): adapted processes on `{t ≥ t₀}`, unconditional and filtration-conditional `σ`-sub-Gaussianity for scalar and inner-product-space processes, almost-sure unit-norm random vectors, and `c_x`-square-bounded predictable processes.
- **Distributional and self-normalized tools** (`sections/tools.tex`, `sections/proofs.tex`, `appendix/mixtures.tex`, `appendix/additional.tex`): Beta moment-generating function bounds, symmetric Beta law of one-dimensional projections on the Euclidean unit sphere `𝕊^{M-1}`, `√(1 / M)`-sub-Gaussianity of the uniform distribution on `𝕊^{M-1}`, Robbins–Siegmund / de la Peña–Klass–Lai method-of-mixtures expectation bounds (for time-varying `(h_t)` at fixed times and time-invariant `h` at stopping times), and the anytime self-normalized concentration inequality for constant `L > 0` (with formal counterexamples for time-varying `(h_t)` and `(L_t)_{t ≥ 1}` documented in `## Formalization Notes`).
- **Stopped process and sequential Johnson–Lindenstrauss theorem** (`sections/intro.tex`, `sections/tools.tex`, `sections/proofs.tex`): good relative-error events `E_t(ε)`, first-violation stopping time `τ(ε)`, trigger lemma, exponential supermartingale `M_t^τ(λ)`, parameter configuration sufficiency, the non-asymptotic sequential random projection bound (`sequential_random_projection`), its matrix-vector formulation `Π_t x_t`, and the stylized spherical sequential decision process.

Reusable background results on Beta/sphere sub-Gaussianity and self-normalized mixture supermartingales are established in `PaperLib.Probability.Distributions.BetaSubgaussian` and `PaperLib.Probability.Martingale.MixtureSelfNormalized`.

## Module Map

- [`Papers/arxiv_2402_14026.lean`](Papers/arxiv_2402_14026/): root module re-exporting all formalization submodules.
- [`Papers/arxiv_2402_14026/Defs.lean`](Papers/arxiv_2402_14026/Defs.lean): probabilistic formalism, good events `goodEvent`, first-violation stopping time `firstViolationNat` / `firstViolation`, stopped difference and variance processes (`stoppedDiff`, `stoppedSum`, `stoppedVarStepSq`, `stoppedVarSumSq`, `stoppedVarNorm`, `stoppedExpMartingale`), matrix-vector notation (`projMatrix`, `dataVec`), and sequential decision filtration (`seqDecisionFiltration`).
- [`Papers/arxiv_2402_14026/SphereAndMixtures.lean`](Papers/arxiv_2402_14026/SphereAndMixtures.lean): Beta MGF bound (`beta_mgf_bound`), spherical inner-product distribution (`sphere_inner_product_beta_law`), uniform sphere sub-Gaussianity (`uniform_sphere_unit_norm_and_subgaussian`, `uniform_sphere_coe_unit_norm_and_subgaussian`), method-of-mixtures bounds (`mixture_fixed_time_expectation_le_one`, `mixture_stopped_expectation_le_one`), anytime self-normalized concentration (`anytime_self_normalized_bound`, `anytime_self_normalized_bound_sqrt`), companion time-varying parameter counterexamples (`time_varying_mixture_stopped_counterexample`, `time_varying_L_anytime_bound_counterexample`), and matrix-vector projection equivalence (`matrix_vector_seq_proj_iff`).
- [`Papers/arxiv_2402_14026/StoppedSupermartingale.lean`](Papers/arxiv_2402_14026/StoppedSupermartingale.lean): trigger lemma (`trigger_lemma`), centered squared-norm recursion (`centeredProjSq_sub_prev`, `centeredProjSq_sub_prev_ae`), conditional sub-Gaussian MGF bound for predictable vector multipliers (`condExp_exp_inner_le_of_isCondSubgaussianVector`), and stopped exponential supermartingale (`stoppedExpMartingale_supermartingale`, `stoppedExpMartingale_integral_one_le_one`).
- [`Papers/arxiv_2402_14026/MainTheorem.lean`](Papers/arxiv_2402_14026/MainTheorem.lean): stopped quadratic variation bounds (`stoppedVarSumSq_le_quad`, `stoppedVarSumSq_ae_le_det`), parameter sufficiency (`config_L_M_suffices`), main sequential random projection theorem (`sequential_random_projection`), and matrix-vector formulation (`sequential_random_projection_matrix_form`).
- [`Papers/arxiv_2402_14026/SphericalModel.lean`](Papers/arxiv_2402_14026/SphericalModel.lean): stylized spherical sequential process (`spherical_sequential_process_satisfies_hypotheses`, `spherical_sequential_random_projection`) and high-dimensional joint non-vacuity witness (`exists_nontrivial_sequential_random_projection_instance`).
- `## Formalization Notes`: formalization notes and counterexamples for time-varying `(h_t)` and `(L_t)_{t ≥ 1}`.
