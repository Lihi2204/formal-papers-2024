# Formalization of *Attention with Markov: A Framework for Principled Analysis of Transformers via Markov Chains* (`arXiv:2402.04161v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of `arXiv:2402.04161v2` (*Attention with
Markov: A Framework for Principled Analysis of Transformers via Markov Chains*, by Ashok Vardhan
Makkuva, Marco Bondaschi, Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, and Michael Gastpar).
Every item below is a locally repairable discrepancy in a compiled statement or proof step, paired
with a formal counterexample and a repaired formalization verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Differentiability condition in Lemma 2 (`proofs.tex:29-39, 460-493`)

- **Source statement**: Lemma 2 (`proofs.tex:29-39`) states the gradient
  formula for $\nabla_{\mathbf{w}} L(\bar{\boldsymbol{\theta}})$ unconditionally for all parameter
  vectors $\bar{\boldsymbol{\theta}} \in \mathbb{R}^D$ (and likewise in the weight-tied case
  $\boldsymbol{\theta} \in \mathbb{R}^{D-d}$).
- **Note**: Because the feed-forward block applies the non-smooth activation
  $\mathrm{ReLU}(z) = \max(0, z)$, the logit $\mathrm{logit}_n$ and population loss $L$ need not be
  differentiable at parameter configurations where a ReLU pre-activation
  $(\mathbf{W}_1 \mathbf{y}_n)_j$ vanishes while $\mathbf{a} \ne 0$ and $\mathbf{W}_2 \ne 0$.
- **Formal counterexamples**: `Papers.arxiv_2402_04161.not_differentiableAt_tiedLoss_at_relu_kink`
  and `Papers.arxiv_2402_04161.not_differentiableAt_untiedLoss_at_relu_kink`
  (`Papers/arxiv_2402_04161/LossAndGrad.lean`) construct an explicit $N = d = m = r = 1$,
  $p = q = 1/4$ parameter point where $(\mathbf{W}_1 \mathbf{y}_0)_0 = 0$ and the one-sided
  directional derivatives along $\mathbf{p}_0$ equal $1/8$ and $1/4$, giving a counterexample to differentiability.
- **Repair and downstream impact**: `hasFDerivAt_untiedLoss`, `hasFDerivAt_untiedLoss_cond`,
  `gradient_untiedLoss_eq`, `gradient_untiedLoss_eq_cond`, `hasFDerivAt_tiedLoss_cond`, and
  `gradient_tiedLoss_eq_cond` assume differentiability of the logits at the evaluation point. This
  holds automatically whenever no ReLU pre-activation vanishes
  (`differentiableAt_logit_of_ne_zero`), whenever $\mathbf{W}_2 = 0$
  (`differentiableAt_logit_of_W_2_zero`), or whenever $\mathbf{a} = 0$
  (`hasFDerivAt_logit_of_a_zero`). Consequently, all downstream applications in Theorems 1, 2, and 3
  hold unconditionally on their respective constructions.

### 2. Hidden-width scaling $d^2$ vs. $dr$ in the proof of Theorem 1 for $p + q > 1$ (`proofs.tex:153-168`)

- **Source statement**: In Appendix B.2 (`proofs.tex:153-168`),
  the feed-forward matrices $\mathbf{W}_1 \in \mathbb{R}^{r \times d}$ and
  $\mathbf{W}_2 = -\mathbf{W}_1^\top \in \mathbb{R}^{d \times r}$ (`background.tex:17`,
  `appendix.tex:33`) are set to $\mathbf{W}_1 = w \mathbf{1}\mathbf{1}^\top$, and lines
  `proofs.tex:161-167` compute $\beta_1 = -w^2 d^2 / 2$ and
  $$w_* = \sqrt{\frac{2}{d^2}\left(1 - \frac{1}{d}\log\frac{(1-p)(1-q)}{pq}\right)}.$$
- **Note**: For general hidden width $r \ne d$, summing over the $r$ hidden units gives
  $\mathbf{W}_2 \mathrm{ReLU}(\mathbf{W}_1 (\tfrac{1}{2}\mathbf{1}_d)) =
  -(w^2 d r / 2)\mathbf{1}_d$, so $\beta_1 = -w^2 d r / 2$ rather than $-w^2 d^2 / 2$. When
  $r \ne d$, substituting the literal $2 / d^2$ formula fails to reproduce the Markov transition
  probability $1 - q$ at $x_n = 1$ and yields loss strictly above the entropy rate.
- **Formal counterexamples**: `Papers.arxiv_2402_04161.proofs_d_sq_vs_dr_counterexample` (valid
  for every $N, d \ge 1$, $r \ne d$, and $(p, q) \in (0, 1)^2$ with $p + q > 1$) and
  `Papers.arxiv_2402_04161.proofs_d_sq_vs_dr_concrete_witness` ($N = d = m = 1$, $r = 2$,
  $p = q = 3/4$) in `Papers/arxiv_2402_04161/GlobalMinima.lean`.
- **Repair and downstream impact**: Replacing $2 / d^2$ by $2 / (dr)$ in `globalMinTiedGt` yields
  the exact Markov kernel and establishes Theorem 1 (`globalMinTiedGt_isGlobalMin`,
  `tiedGlobalMin_exists`, `untiedGlobalMin_exists`) for all $N, d, r \ge 1$.

### 3. Ray-differentiability and contradiction step in the proof of Theorem 2 (`proofs.tex:346-374`)

- **Source statement**: In Appendix B.4 (`proofs.tex:346-374`),
  local minimality of $\boldsymbol{\theta}_\pi$ is argued by supposing that non-local-minimality
  produces a unit direction $\mathbf{d}$ with $L(\varepsilon \mathbf{d}) < L(0)$ for all
  $0 < \varepsilon \le \varepsilon_0$, and then evaluating the directional gradient
  $\langle \nabla L(\varepsilon \mathbf{d}), \mathbf{d} \rangle$ for $0 < \varepsilon \le \varepsilon_1$
  and applying the fundamental theorem of calculus.
- **Note**: In addition to the multivariable non-equivalence between ray-wise local
  minimality and neighborhood local minimality, the gradient
  $\nabla L(\boldsymbol{\theta}_\pi + \varepsilon \mathbf{u})$ need not exist for any
  $\varepsilon > 0$ along a ray $\mathbf{u}$ when $\boldsymbol{\theta}_\pi$ places a ReLU unit on a
  kink $(\mathbf{W}_1 \mathbf{p}_n)_j = 0$ (which is permitted by `proofs.tex:217`, where
  $\{\mathbf{p}_n\}$ and $\mathbf{W}_1$ are arbitrary).
- **Formal counterexample**: `Papers.arxiv_2402_04161.not_differentiableAt_tiedLoss_along_unit_ray`
  (`Papers/arxiv_2402_04161/LocalOptima.lean`) constructs a valid $\boldsymbol{\theta}_\pi$ with
  $N = d = m = r = 1$, $p = q = 3/4$, $\mathbf{p}_0 = 0$, $\mathbf{W}_1 = [1]$ and a unit vector
  $\mathbf{u}$ (`‖u‖ = 1`) such that `tiedLoss (3 / 4) (3 / 4)` fails to be differentiable at
  $\boldsymbol{\theta}_\pi + \varepsilon \mathbf{u}$ for every $\varepsilon > 0$.
- **Repair and downstream impact**: Theorem 2 itself holds in full generality as stated. In
  `Papers/arxiv_2402_04161/LocalOptima.lean`, `tiedLoss_localMinTied_coercive_lowerBound` and
  `isLocalMin_localMinTied` prove `IsLocalMin (tiedLoss p q) θπ` directly on a full Euclidean ball
  using the positive-definiteness of $\mathbf{H}_\alpha$ (`hessianAlpha_posDef`,
  `hessianAlpha_coercive`) together with uniform second-order Taylor and Lipschitz bounds for
  softmax and ReLU, without requiring ray reduction or differentiability of ReLU away from
  $\boldsymbol{\theta}_\pi$.

### 4. Missing scaling factor $w_1 d$ in intermediate hidden activations in Appendix D (`appendix.tex:170-185`)

- **Source statement**: Under the low-rank ansatz $\mathbf{e} = e \mathbf{v}$,
  $\mathbf{p}_n = p \mathbf{v}$, $\mathbf{W}_1 = w_1 \mathbf{w}\mathbf{v}^\top$ with
  $\mathbf{v} \in \{-1, 1\}^d$, $\mathbf{w} \in \{-1, 1\}^r$, $p < 0$, and $e + p > 0$,
  `appendix.tex:168` derives $\mathbf{W}_1 \mathbf{y}_n = w_1 d (e x_n + p)\mathbf{w}$, after which
  `appendix.tex:172-185` writes $r_i = e + p$ (when $x_n = 1, w_i = 1$) and $r_i = -p$ (when
  $x_n = 0, w_i = -1$) for $\mathbf{r} = \mathrm{ReLU}(\mathbf{W}_1 \mathbf{y}_n)$.
- **Note**: For $w_1 \ge 0$ (satisfied by the empirical value $w_1 = 0.3264$ in
  `appendix.tex:217`), the exact nonzero coordinates of $\mathbf{r}$ are $w_1 d (e + p)$ and
  $w_1 d (-p)$, carrying the factor $w_1 d$. The subsequent lines `appendix.tex:189-208` (and the
  final low-rank logit formula in Appendix D) include the resulting factor $w_1^2 d$ accurately.
- **Formal counterexample**: `Papers.arxiv_2402_04161.appendixC_relu_missing_factor_counterexample`
  (`Papers/arxiv_2402_04161/Transformer.lean`).
- **Formalization**: `appendixC_relu_exact` states the exact scaled ReLU activation, and
  `tiedLogit_eq_lowRank_of_W_O_zero` proves the final Appendix D low-rank logit formula
  under $w_1 \ge 0$ and $\mathbf{W}_O = 0$.

## Source & Attribution

- **Title**: *Attention with Markov: A Framework for Principled Analysis of Transformers via Markov Chains*
- **Author(s)**: Ashok Vardhan Makkuva, Marco Bondaschi, Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar
- **Copyright**: Copyright © 2025 Ashok Vardhan Makkuva, Marco Bondaschi, Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04161 (`arXiv:2402.04161v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of all theoretical definitions, lemmas, theorems,
remarks, and algebraic derivations in the compiled source of `arXiv:2402.04161v2`, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
megatheorems.

Specifically, the formalization covers:
- The first-order binary Markov chain model $(\boldsymbol{\pi}(p, q), \mathbf{P}(p, q))$,
  stationary distribution, entropy rate $H(x_{n+1} \mid x_n)$, marginal entropy
  $H(\boldsymbol{\pi})$, mutual information $I(x_n; x_{n+1})$, stationary trajectory law, and the
  symmetric $S$-state Markov chain generalization (Sections 2.2, 4.1, and 4.3).
- The single-layer causal single-head softmax transformer architecture without layer normalization,
  its uni-embedding reduction, weight-tied ($\mathbb{R}^{D-d}$) and untied ($\mathbb{R}^D$)
  Euclidean/Frobenius parameter spaces, and the population next-token cross-entropy loss (Sections
  2.1, 3, and Appendix A).
- Lemma 1 (KL-divergence decomposition of the population loss), Remark 3, Lemma 2 (gradient
  computation under differentiability), and Remark 4 (Appendix B).
- Theorem 1 (explicit global minima achieving the Markov kernel and entropy rate for all
  $(p, q) \in (0, 1)^2$, both with and without weight tying) and Remark 1 (infinite multiplicity of
  global minima) (Section 3.1 and Appendix B).
- Theorem 2 (existence of bad local minima $\boldsymbol{\theta}_\pi$ representing the unigram
  distribution when $p + q > 1$ with weight tying, Hessian $\mathbf{H}_\alpha$ positive-definiteness
  via Schur complements, and a direct uniform second-order Taylor proof of local minimality) and
  Remark 2 (mutual-information suboptimality gap) (Section 4.1 and Appendix B).
- Theorem 3 (every canonical untied extension $\bar{\boldsymbol{\theta}}_\pi$ is a stationary saddle
  point with indefinite Hessian when $p + q > 1$ and $d \ge 1$) (Section 4.2 and Appendix B).
- The Appendix D low-rank algebraic logit formula.

Experimental training runs, hyperparameter tables, and empirical plots (Figures 1, 3–5; Tables 1–2;
empirical discussions in Sections 3.1, 4.1–4.4, and numerical plug-ins in Appendix D) are empirical
observations rather than mathematical claims and are outside the scope of formal proof. Four local
statement or proof-step discrepancies found in the compiled source are documented with formal
counterexamples and repairs in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2402_04161` and are re-exported by
`Papers/arxiv_2402_04161.lean`:

- `Papers/arxiv_2402_04161/MarkovChain.lean`: Sigmoid and binary cross-entropy logit Taylor bounds,
  first-order binary Markov kernel $\mathbf{P}(p, q)$, stationary distribution $\boldsymbol{\pi}(p, q)$
  and `ProbabilityTheory.Kernel.Invariant` witness, entropy rate, mutual information, stationary
  trajectory distribution `seqProb` bridged to `ProbabilityTheory.markovChainPrefixLaw`, tower
  expectations, and the symmetric $S$-state chain.
- `Papers/arxiv_2402_04161/Weights.lean`: `BackboneWeights`, `TiedWeights`, and `UntiedWeights`
  equipped with Euclidean/Frobenius `InnerProductSpace ℝ` and `FiniteDimensional ℝ` instances,
  the embedding `TiedWeights.toUntiedCLM`, norm bounds, and coordinate continuous linear maps.
- `Papers/arxiv_2402_04161/Transformer.lean`: Single-layer causal transformer forward pass
  (`fullEmbed`, `uniEmbed`, `attWeight` via `Finset.softmax`, `attnOut`, `ffOut`, `logit`,
  `predProb`, and weight-tied counterparts), causal-masking and zero-weight simplifications,
  `untiedLoss` / `tiedLoss`, and the Appendix D low-rank logit derivation and counterexample.
- `Papers/arxiv_2402_04161/LossAndGrad.lean`: Lemma 1 (`untiedLoss_eq_kl_add_entropyRate`,
  `tiedLoss_eq_kl_add_entropyRate`), Remark 3, layer differentiability, Lemma 2
  (`hasFDerivAt_untiedLoss`, `gradient_untiedLoss_eq_cond`, `gradient_tiedLoss_eq_cond`), Remark 4,
  and ReLU-kink non-differentiability counterexamples.
- `Papers/arxiv_2402_04161/GlobalMinima.lean`: Explicit global minima `globalMinTiedLe`
  ($p + q \le 1$) and `globalMinTiedGt` ($p + q > 1$, with corrected $2 / (dr)$ scaling), Theorem 1
  (`tiedGlobalMin_exists`, `untiedGlobalMin_exists`), Remark 1 (`tiedGlobalMin_set_infinite`,
  `untiedGlobalMin_set_infinite`), and the $d^2$ vs. $dr$ formalization note counterexamples.
- `Papers/arxiv_2402_04161/LocalOptima.lean`: Unigram critical points `localMinTied` and
  `localMinUntied`, Remark 2, weight-tied Hessian $\mathbf{H}_\alpha$, Schur-complement covariance
  identity, positive-definiteness and spectral coercivity, Theorem 2
  (`tiedLoss_localMinTied_coercive_lowerBound`, `isLocalMin_localMinTied`), ray
  non-differentiability counterexample at ReLU kinks, Theorem 3 (`untiedHessianAlpha_indefinite`,
  `isSaddlePoint_localMinUntied`), and joint intended-domain non-vacuity witness
  (`intendedDomain_localOptima_witness`).

## Source Correspondence

| Compiled Source Item (`arXiv:2402.04161v2`) | Lean Declaration(s) in `Papers.arxiv_2402_04161` |
|:--- |:--- |
| Section 2.1, 3, Appendix A (`background.tex:6-26`, `framework.tex:18-41`, `appendix.tex:17-44`) | `fullEmbed_eq_uniEmbed`, `embedVec`, `attWeight`, `attnOut`, `ffOut`, `logit`, `predProb`, `untiedLoss`, `tiedLoss` |
| Section 2.2 (`background.tex:38-60`, `figures/markov_model.tex`) | `markovKernel`, `stationaryDist`, `markovTransitionKernel_invariant`, `entropyRate`, `seqProb_eq_markovChainPrefixLaw` |
| Theorem 1 (`thm:globalmin_tie`, `framework.tex:55-70`, `proofs.tex:51-204`) | `globalMinTiedLe_isGlobalMin`, `globalMinTiedGt_isGlobalMin`, `tiedGlobalMin_exists`, `untiedGlobalMin_of_tied`, `untiedGlobalMin_exists` (with $d^2$ vs. $dr$ repair; see `## Formalization Notes`) |
| Remark 1 (`framework.tex:77-80`) | `tiedGlobalMin_set_infinite`, `untiedGlobalMin_set_infinite` |
| Theorem 2 (`thm:localmin_tie`, `firstorder.tex:26-39`, `proofs.tex:206-375`) | `localMinTied`, `tiedPredProb_localMinTied`, `tiedLoss_localMinTied`, `hasGradientAt_tiedLoss_localMinTied_zero`, `hessianAlpha_posDef`, `tiedLoss_localMinTied_coercive_lowerBound`, `isLocalMin_localMinTied` (see `## Formalization Notes`) |
| Remark 2 (`firstorder.tex:41-44`) | `mutualInformation_nonneg`, `mutualInformation_eq_zero_iff`, `tiedLoss_localMinTied_sub_entropyRate`, `tiedLoss_globalMinTiedGt_lt_localMinTied` |
| Theorem 3 (`thm:localmin_notie`, `firstorder.tex:101-104`, `proofs.tex:381-432`) | `localMinUntied`, `untiedHessianAlpha_not_posDef`, `untiedHessianAlpha_indefinite`, `not_isLocalMin_untiedLoss_localMinUntied`, `not_isLocalMax_untiedLoss_localMinUntied`, `isSaddlePoint_localMinUntied` |
| Section 4.3 (`firstorder.tex:115-155`, `figures/markov_5state.tex`) | `multiStateKernel`, `multiStateStationaryDist`, `multiStateKernel_row_sum`, `multiStateStationaryDist_vecMul_kernel`, `multiStateKernel_two_eq_markovKernel` |
| Lemma 1 (`lmm:loss_kl`, `proofs.tex:8-18, 434-458`) | `untiedLoss_eq_kl_add_entropyRate`, `tiedLoss_eq_kl_add_entropyRate`, `untiedLoss_eq_entropyRate_iff`, `tiedLoss_eq_entropyRate_iff` |
| Remark 3 (`proofs.tex:20-23`) | `isGlobalMin_untiedLoss_of_predProb_eq`, `isGlobalMin_tiedLoss_of_predProb_eq` |
| Lemma 2 (`lmm:grad_comp`, `proofs.tex:29-39, 460-493`) | `hasFDerivAt_untiedLoss`, `hasFDerivAt_untiedLoss_cond`, `gradient_untiedLoss_eq`, `gradient_untiedLoss_eq_cond`, `hasFDerivAt_tiedLoss_cond`, `gradient_tiedLoss_eq_cond` (guarded by logit differentiability; see `## Formalization Notes`) |
| Remark 4 (`proofs.tex:40-43`) | `hasGradientAt_untiedLoss_zero_of_predProb_eq`, `hasGradientAt_tiedLoss_zero_of_predProb_eq` |
| Appendix D (`appendix.tex:121-238`, low-rank logit formula) | `appendixC_relu_exact`, `tiedLogit_eq_lowRank_of_W_O_zero` (see `## Formalization Notes`) |
