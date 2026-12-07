# Completeness of Uniformly Discrete Translates in $L^p(\mathbb{R})$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nir Lev, *Completeness of uniformly discrete translates in
$L^p(\mathbb{R})$* (`arXiv:2401.15588v2`, 2025).

## Source & Attribution

- **Title**: *Completeness of uniformly discrete translates in $L^p(\mathbb{R})$*
- **Author(s)**: Nir Lev
- **Copyright**: Copyright © 2024 Nir Lev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15588 (`arXiv:2401.15588v2`); arXiv math.CA (submitted January 28, 2024; revised January 9, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, corollary, and theorem of `arXiv:2401.15588v2` — including
H. J. Landau's cited 1964 completeness theorem for sparse regular exponentials on multi-interval
domains (`[Lan64]`) — is proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

In the paper, $L^p(\mathbb{R})$ for $p > 1$ denotes the finite-exponent Lebesgue spaces
$1 < p < \infty$ (the dual exponent $q = p / (p - 1)$ in Proposition 5.2 is finite, and continuous
functions of Schwartz decay are not dense in $L^\infty(\mathbb{R})$). In Lean 4, Theorem 1.1 and
Proposition 5.2 are stated both over real exponents `p : ℝ` with `1 < p` (`ENNReal.ofReal p`) and
over extended exponents `p : ℝ≥0∞` with `1 < p` and `p ≠ ⊤`.

## Module & Theorem Map

### Shared Prerequisites (`PaperLib`)

- `PaperLib/Analysis/Fourier/EntireBlockZeros.lean`:
  - `ValueDistribution.planarPoissonIntegral_abs_im_eq`, `ValueDistribution.planarPoissonIntegral_abs_im_le`:
    closed-form evaluation and upper bound for the planar Poisson integral of $\zeta \mapsto |\mathrm{Im}\,\zeta|$ on $B(0, R)$ at $-a$.
  - `ValueDistribution.neg_log_norm_blaschkeFactor_real_ge`: real-zero Blaschke lower bound on shifted disks.
  - `Complex.entire_eq_zero_of_expType_lt_pi_of_block_zeros`: uniqueness theorem for entire functions of exponential type $< \pi$ vanishing along integer blocks $[A_m, B_m) \cap \mathbb{N}$ with $A_m \to \infty$ and $\log A_m / \log B_m \to 0$.
- `PaperLib/Analysis/Fourier/LandauExponentials.lean` (Theorem 3.1, citing H. J. Landau 1964):
  - `Fourier.landauDomain`, `Fourier.landauExp`, `Fourier.landauSeq`, `Fourier.abs_landauSeq_sub_lt`:
    multi-interval domains $\Omega_{h, K} = \bigcup_{|k| \le K} [k + h, k + 1 - h]$ and explicit $\varepsilon$-perturbed integer frequency sequences $\lambda_n = n + \theta_r$.
  - `Fourier.landau_annihilator_eq_zero`, `Fourier.landau_complete_continuousMap`,
    `Fourier.exists_landau_complete_exponentials`: completeness of $\{e^{2\pi i \lambda_n t}\}_{n > N}$ in $C(\Omega_{h, K}, \mathbb{C})$ for all $0 < h < 1/2$, $K \in \mathbb{N}$, and $N \in \mathbb{N}$.

### Paper Formalization (`Papers/arxiv_2401_15588/`)

- `Papers/arxiv_2401_15588/WeightedExponentials.lean` (Sections 2, 3, 4.1, 4.2, and entire approximation in Section 4.3):
  - `expBasis`, `schwartzMul`, `compactFourierEval`: exponentials $e_x(t) = e^{2\pi i x t}$, Schwartz multiplication, and pointwise Fourier evaluation $\widehat{\alpha}(x) = \alpha(e_{-x})$ for compactly supported tempered distributions.
  - `landau_temperedDistribution_eq_zero` (Corollary 3.2): mollification proof that any tempered distribution supported in $\Omega_{h, K}$ whose Fourier transform vanishes on $\{-\lambda_n\}_{n > N}$ is zero.
  - `I0`, `mem_I0_iff`, `isClosed_I0`, `completeSpace_I0`, `baireSpace_I0`, `separableSpace_I0` (Definition 4.1 and Eq. (4.1)): the closed flat Schwartz subspace $I_0(\mathbb{R}) = \{f \in \mathcal{S}(\mathbb{R}) : \forall n \in \mathbb{Z},\, \forall j \in \mathbb{N},\, f^{(j)}(n) = 0\}$ and its complete, separable, Baire metrizable topology.
  - `J0`, `J0_subset_I0`, `dense_J0_I0` (Lemma 4.3): density in $I_0(\mathbb{R})$ of compactly supported smooth functions vanishing in a neighborhood of $\mathbb{Z}$.
  - `exists_schwartz_ne_zero_on_Icc`: approximation of compactly supported Schwartz functions by Schwartz functions nonvanishing on $[-R, R]$ via vertically shifted Paley–Wiener entire extensions.
- `Papers/arxiv_2401_15588/ResidualCompleteness.lean` (Sections 4.1, 4.3, 4.4):
  - `weightedExpI0`, `fourier_weightedExpI0`: weighted exponential maps $\varphi(t) e^{2\pi i \lambda t}$ in $I_0(\mathbb{R})$ and their Fourier conjugation to Schwartz translations.
  - `residual_weighted_exponentials_landau`, `exists_weighted_exponentials_landau` (Theorem 4.4): Baire-category residuality in $I_0(\mathbb{R})$ of weights generating tail-complete weighted exponential systems along Landau's sequence.
  - `exists_complete_weighted_exponentials_I0` (Theorem 4.2): inductive block-gluing construction producing $\lambda_n = n + o(1)$ and $\varphi \in I_0(\mathbb{R})$ with $\{\varphi(t) e^{2\pi i \lambda_n t}\}_{n > N}$ complete in $I_0(\mathbb{R})$ for every $N$.
- `Papers/arxiv_2401_15588/TranslatesCompleteness.lean` (Sections 1.2 and 5):
  - `IsAdmissibleTranslateSpace`: Banach spaces $X$ with continuous dense Schwartz embedding $\iota : \mathcal{S}(\mathbb{R}) \to X$ whose dual functionals $\alpha \in X^*$ satisfy $\mathrm{supp}(\widehat{\alpha}) \subseteq \mathbb{Z} \implies \alpha = 0$ (Section 5.1, conditions `(i)` and `(ii)`).
  - `lp_isAdmissibleTranslateSpace`, `lp_ennreal_isAdmissibleTranslateSpace`, `lp_two_isAdmissibleTranslateSpace` (Proposition 5.2): verification of conditions `(i)` and `(ii)` for $L^p(\mathbb{R})$, $1 < p < \infty$.
  - `dense_fourierImage_I0_of_admissible`, `complete_translates_of_complete_weighted_exponentials`, `exists_complete_translates_admissible` (Theorem 5.1): existence of $\lambda_n = n + o(1)$ and $f \in \mathcal{S}(\mathbb{R})$ whose tail translates $\{f(\cdot - \lambda_n)\}_{n > N}$ are complete in every admissible Banach space $X$.
  - `exists_complete_translates_Lp`, `exists_complete_translates_Lp_ennreal`, `coeFn_compSubConstCLM_toLp`, `exists_uniformly_discrete_tail_of_tendsto_sub_nat` (Theorem 1.1 and uniform discreteness, Eq. (1.1)): existence of $\lambda_n = n + o(1)$ and $f \in \mathcal{S}(\mathbb{R})$ whose tail translates $\{f(\cdot - \lambda_n)\}_{n > N}$ are complete in $L^p(\mathbb{R})$ for every $1 < p < \infty$ and uniformly discrete on positive tails.
