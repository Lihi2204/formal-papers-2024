# Tighter Bounds on the Information Bottleneck with Application to Deep Learning

## Formalization Notes

The notes below record mathematical discrepancies identified in Nir Weingarten, Zohar Yakhini, Moshe Butman, and Ran Gilad-Bachrach, *"Tighter Bounds on the Information Bottleneck with Application to Deep Learning"*, `arXiv:2402.07639v1` (`arxiv_version.tex`), together with formal counterexamples and amended statements in `Papers/arxiv-2402.07639/`.

### 1. Typographical Sign and $\beta$ Omission in Equation (8) (`arxiv_version.tex:452-457`)

- **Location**: Section 3.1, Equation (8) (`arxiv_version.tex`, lines 452–457).
- **Printed expression**:
  $$L_{\mathrm{UB}} \equiv \iint p^*(x)p^*(z \mid x)\log\!\left(\frac{p^*(z \mid x)}{r(z)}\right)dx\,dz - \iiint p^*(x)p^*(y \mid x)p^*(z \mid x)\log c(y \mid z)\,dx\,dy\,dz + \min\!\left\{H_{p^*}(Y), -\iint c(y,z)\log c(y \mid z)\,dy\,dz\right\}.$$
- **Note**:
  1. The Lagrange multiplier $\beta$ multiplying the rate KL term $\mathbb{E}_{p^*(x)}[D_{\mathrm{KL}}(p^*(z \mid x) \Vert r(z))]$ is omitted in Equation (8) despite being stated in $L_{\mathrm{IB}} = \beta \cdot I(Z; X) - I(Z; Y)$ immediately below (`arxiv_version.tex:460`) and included in Equation (9) (`arxiv_version.tex:470-477`).
  2. In Equation (7) (`arxiv_version.tex:443-445`), the relevance lower bound is printed with $-\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$ instead of the $+\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$ sign derived in Equation (6) (`arxiv_version.tex:435-437`). Combining $I(Z; X) \le \mathbb{E}_{p^*(x)}[D_{\mathrm{KL}}(p^*(z \mid x) \Vert r(z))]$ (Equation (3), line 408) with the corrected relevance bound $I(Z; Y) \ge \mathbb{E}_{p^*(x,y)p^*(z \mid x)}[\log c(Y \mid Z)] + \min\{H_{p^*}(Y), H_c(Y \mid Z)\}$ in $L_{\mathrm{IB}} = \beta I(Z; X) - I(Z; Y)$ yields
     $$L_{\mathrm{IB}} \le \beta\,\mathbb{E}_{p^*(x)}\!\left[D_{\mathrm{KL}}(p^*(z \mid x) \Vert r(z))\right] - \mathbb{E}_{p^*(x,y)p^*(z \mid x)}[\log c(Y \mid Z)] - \min\{H_{p^*}(Y), H_c(Y \mid Z)\},$$
     matching the $-\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$ sign in the variational objective $L_{\mathrm{VUB}}$ (Equation (9), `arxiv_version.tex:470-477`). With the printed $+\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$ sign, Equation (8) sits strictly above $L_{\mathrm{VIB}}$ whenever $\min\{H_{p^*}(Y), H_c(Y \mid Z)\} > 0$ (differing by $2\min\{H_{p^*}(Y), H_c(Y \mid Z)\}$).
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2402_07639.exists_printedLUB_sign_counterexample` in `Papers/arxiv-2402.07639/VariationalBounds.lean` constructs a uniform binary source/label pair (`Bool × Bool`), deterministic identity encoder and decoder, uniform prior, and $\beta = 1$, where `vubObjective` is strictly smaller than `printedLUB` by $2 \log 2 > 0$.
  - Repair: `Papers.arxiv_2402_07639.ibObjective_le_upperBound` (`Papers/arxiv-2402.07639/Bounds.lean`) and `Papers.arxiv_2402_07639.ibObjective_le_vubObjective` (`Papers/arxiv-2402.07639/VariationalBounds.lean`).

### 2. Sharpness & Differential Entropy Conditions for VUB Tightness (`arxiv_version.tex:509-511`)

- **Location**: Section 3.4, tightness claim (`arxiv_version.tex`, lines 509–511).
- **Printed statement**:
  > *"In terms of tightness we have that VUB is a tighter theoretical bound on the IB objective than VIB for any $Y$ such that $H(Y)>0$, and a tighter empirical bound for all $Y$."*
- **Note**:
  - Over discrete label spaces with Shannon entropy $H(Y) > 0$, conditional entropy satisfies $H_c(Y \mid Z) \ge 0$, so non-strict tightness $L_{\mathrm{VUB}} \le L_{\mathrm{VIB}}$ holds unconditionally (`vubObjective_le_vibObjective`), while strict inequality $L_{\mathrm{VUB}} < L_{\mathrm{VIB}}$ requires both $H(Y) > 0$ and $H_c(Y \mid Z) > 0$ (`vubObjective_lt_vibObjective`; if $c(\cdot \mid z)$ is deterministic on the support of $p_e(z)$, then $H_c(Y \mid Z) = 0$ and $L_{\mathrm{VUB}} = L_{\mathrm{VIB}}$).
  - Over continuous label spaces where $H$ denotes differential entropy $h$, $h(Y) > 0$ alone does not prevent the predictive differential entropy from being negative; when $h_c(Y \mid Z) < 0 < h(Y)$, $-\min\{h(Y), h_c(Y \mid Z)\} = -h_c(Y \mid Z) > 0$, reversing the inequality between $L_{\mathrm{VUB}}$ and $L_{\mathrm{VIB}}$.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2402_07639.exists_continuous_negative_condEntropy_counterexample` in `Papers/arxiv-2402.07639/VariationalBounds.lean` proves that the unit-variance Gaussian $\mathcal{N}(0, 1)$ has positive differential entropy $h(\mathcal{N}(0, 1)) > 0$ whereas the concentrated Gaussian $\mathcal{N}(0, 10^{-2})$ has negative differential entropy $h(\mathcal{N}(0, 10^{-2})) < 0$.
  - Repair: In the discrete setting, `Papers.arxiv_2402_07639.vubObjective_le_vibObjective` holds unconditionally and `Papers.arxiv_2402_07639.vubObjective_lt_vibObjective` holds under $0 < H(Y)$ and $0 < H_c(Y \mid Z)$ (`Papers/arxiv-2402.07639/VariationalBounds.lean`).

## Source & Attribution

- **Title**: *Tighter Bounds on the Information Bottleneck with Application to Deep Learning*
- **Author(s)**: Nir Weingarten, Zohar Yakhini, Moshe Butman, Ran Gilad-Bachrach
- **Copyright**: Copyright © 2024 Nir Weingarten, Zohar Yakhini, Moshe Butman, Ran Gilad-Bachrach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07639 (`arXiv:2402.07639v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This folder contains a complete Lean 4 formalization of all mathematical definitions, derivations, and inequalities in Sections 1.1, 2.1, and 3 of Nir Weingarten, Zohar Yakhini, Moshe Butman, and Ran Gilad-Bachrach, *"Tighter Bounds on the Information Bottleneck with Application to Deep Learning"* (`arXiv:2402.07639v1`), formalized inside `namespace Papers.arxiv_2402_07639` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The main variational and empirical bounds (`ibObjective_le_vubObjective`, `vubObjective_le_vibObjective`, `vubObjective_lt_vibObjective`, `empiricalVUB`, and `ibObjective_empiricalJointPMF_le_empiricalVUB`) formalize the discrete finite-alphabet PMF setting; in particular, `empiricalVUB` averages the decoder cross-entropy and conditional entropy over the encoder distribution $e(z \mid x_n)$ rather than single-sample Monte Carlo over a continuous Gaussian latent. Separately, `measure_mutualInfo_le_klDiv_prior` covers the general measure-theoretic rate upper bound $I(X; Z) \le D_{\mathrm{KL}}(P_{X,Z} \Vert P_X \otimes R)$, and `diagGaussianPriorKL_eq_sum` covers the closed-form diagonal Gaussian KL divergence against $\mathcal{N}(0, I)$.

Sections 4 and 5 of `arXiv:2402.07639v1` report empirical classification accuracy, compression-relevance trade-off curves, and adversarial attack tables on ImageNet and IMDB benchmarks and contain no mathematical theorems.

## Module Map

- [`Papers/arxiv-2402.07639.lean`](Papers/arxiv_2402_07639/): Public umbrella re-exporting the three modules below.
- [`Papers/arxiv-2402.07639/Bounds.lean`](Papers/arxiv_2402_07639/Bounds.lean):
  - Joint source-label law (`ibJointPMF`), source/label marginals (`ibSourceX`, `ibTargetY`), Markov-chain latent/label marginals (`ibMarginalYZ`, `ibMarginalZ`), IB rate `ibRate` ($I(X;Z)$), relevance `ibRelevance` ($I(Y;Z)$), and IB objectives `ibObjective` (`arxiv_version.tex:460`) and `ibObjectiveTishby` (`arxiv_version.tex:251`).
  - Measure-theoretic and discrete encoder KL upper bounds on $I(X;Z)$ (`measure_mutualInfo_le_klDiv_prior`, `ibRate_le_priorKLExpectation`, Equation (3)).
  - Decoder cross-entropy and conditional entropy lower bounds on $I(Y;Z)$ (`ibRelevance_ge_neg_decoderCrossEntropy_add_entropy` (Equation (5)), `ibRelevance_ge_truncated` (Equation (6)), `ibRelevance_ge_markov_truncated` (Equation (7))).
  - Non-variational upper bound on $L_{\mathrm{IB}}$ (`ibObjective_le_upperBound`, Equation (8)).
- [`Papers/arxiv-2402.07639/VariationalBounds.lean`](Papers/arxiv_2402_07639/VariationalBounds.lean):
  - Variational Information Bottleneck objective `vibObjective` and Variational Upper Bound `vubObjective` (Equation (9)).
  - Core upper bound `ibObjective_le_vubObjective` ($L_{\mathrm{IB}} \le L_{\mathrm{VUB}}$).
  - Unconditional discrete tightness `vubObjective_le_vibObjective` ($L_{\mathrm{VUB}} \le L_{\mathrm{VIB}}$) and strict tightness `vubObjective_lt_vibObjective` ($L_{\mathrm{VUB}} < L_{\mathrm{VIB}}$ whenever $H(Y) > 0$ and $H_c(Y \mid Z) > 0$).
  - Constructive counterexamples `exists_printedLUB_sign_counterexample` and `exists_continuous_negative_condEntropy_counterexample` accompanying `## Formalization Notes`.
- [`Papers/arxiv-2402.07639/EmpiricalAndGaussian.lean`](Papers/arxiv_2402_07639/EmpiricalAndGaussian.lean):
  - Finite-sample empirical joint law `empiricalJointPMF`, empirical label marginal `empiricalLabelPMF`, sample decoder entropy `sampleDecoderEntropy`, and empirical objectives `empiricalVIB` and `empiricalVUB` (Equation (10)).
  - Sample-wise inequalities `empiricalVUB_le_empiricalVIB` and `empiricalVUB_lt_empiricalVIB`, exact identity `empiricalVIB_eq_vibObjective_empiricalJointPMF`, Jensen concavity bridge `vubObjective_empiricalJointPMF_le_empiricalVUB`, and full chain `ibObjective_empiricalJointPMF_le_empiricalVUB`.
  - Diagonal Gaussian prior KL divergence `diagGaussianPriorKL_eq_sum` and non-degenerate intended-domain witness `exists_nondegenerate_vub_strict_sandwich`.
