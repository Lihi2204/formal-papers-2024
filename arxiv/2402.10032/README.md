# Dimension-free Structured Covariance Estimation (`arXiv:2402.10032v1`)

Lean 4 formalization of Nikita Puchkin and Maxim Rakhuba, *Dimension-free Structured Covariance
Estimation* (`arXiv:2402.10032v1`, `main_colt.tex`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Nikita Puchkin and Maxim Rakhuba, *Dimension-free Structured
Covariance Estimation* (`arXiv:2402.10032v1`, `main_colt.tex`), several minor algebraic,
constant, and proof-step adjustments were identified in the compiled preprint. Each statement
repair below is accompanied by a machine-checked counterexample where applicable and a repaired
formal statement proved under standard Lean axioms.

### 1. Second parameter branch in Proposition 2.4 (Section 2 and Appendix B, Step 3)

- **Source statement**: Proposition 2.4 states that for the structured matrix model
  $\mathbb{X} = \sum_{j=1}^K B_j \mathbb{Y}_j A_j^\top$ (Eq. (9)), $\mathrm{vec}(\mathbb{X})$
  satisfies Assumption 2.3 with $\Sigma = \sum_{j=1}^K (A_j A_j^\top) \otimes (B_j B_j^\top)$ and
  $\omega \le \max\big(2 \omega_{\max},\, 16 \sqrt{(2 + 2 \omega_{\max}) / \log 2}\big)$.
- **Adjustment**: In Appendix B, Step 3 (Eq. (32)), applying Lemma B.2 and Lemma B.3 a second time
  with multiplier $8 \sqrt{(2 + 2 \omega_{\max}) / \log 2}$ introduces a second factor of
  $(1 + \omega_{\max}) / \log 2$ (squaring $(1 + \omega_{\max}) / \log 2$), giving
  $\frac{128 (1 + \omega_{\max})^2}{(\log 2)^2}$ rather than $\frac{128 (1 + \omega_{\max})}{\log 2}$.
  Propagating this factor through Steps 4–5 yields the corrected second branch
  $16 \sqrt{2} (1 + \omega_{\max}) / \log 2$, which remains $O(\omega_{\max})$ (matching the
  linear order of the first branch $2 \omega_{\max}$).
- **Formalization**: `Papers.arxiv_2402_10032.hasQuadFormExpMoment_sum_mul_transpose` and
  `Papers.arxiv_2402_10032.hasQuadFormExpMoment_sum_mul_transpose_of_le` (`MatrixModelOrlicz.lean`)
  prove Proposition 2.4 with the corrected bound
  $\omega = \max\big(2 \omega_{\max},\, 16 \sqrt{2} (1 + \omega_{\max}) / \log 2\big)$ and
  generalize to arbitrary positive-semidefinite $\Sigma$.

### 2. Rank equality vs. upper bound in Eq. (12) (Section 3)

- **Source statement**: In the proof of Theorem 2.5 (Section 3, Eq. (12)), the preprint writes
  $\mathrm{rank}(\mathcal{R}(\Sigma)) = K$ for $\Sigma = \sum_{j=1}^K \Phi_j \otimes \Psi_j$ with
  arbitrary positive-semidefinite factors $\Phi_j, \Psi_j$.
- **Discrepancy & counterexample**: Without linear independence of the Kronecker factors,
  $\mathcal{R}(\Sigma)$ is a sum of $K$ rank-one matrices and therefore satisfies
  $\mathrm{rank}(\mathcal{R}(\Sigma)) \le K$, with strict inequality possible. In
  `Papers.arxiv_2402_10032.exists_counterexample_ro_sigma_rank_eq` (`MainResults.lean`), taking
  $K = 2$, $p = q = 1$, and $\Phi_1 = \Phi_2 = \Psi_1 = \Psi_2 = [1]$ (all strictly positive
  definite) gives $\mathcal{R}(\Sigma) = [2]$, which has rank $1 < 2 = K$.
- **Formalization**: `Papers.arxiv_2402_10032.rank_rearrangement_sum_kronecker_le`
  (`KroneckerRearrangement.lean`) proves
  $\mathrm{rank}(\mathcal{R}(\sum_{j \in s} \Phi_j \otimes \Psi_j)) \le |s|$, which suffices
  for the oracle inequality in Theorem 2.5 (`nuclearPenalizedLS_rank_bound_le`).

### 3. Support quadratic-form constant `13` vs. `52` in Lemma 4.4 and Appendix E

- **Source statement**: Lemma 4.4 (Section 4) and Appendix E (Proof of Lemma 4.4) bound
  $\lVert \Sigma^{1/2} (P \otimes Q) \Sigma^{1/2} \rVert_{\mathrm{F}}^2$ on the truncated support
  $\Upsilon(U, V)$ by $13 \big(\sum_{j=1}^K \lVert \Phi_j \rVert_{\mathrm{op}}
  \lVert \Psi_j \rVert_{\mathrm{op}}\big)^2$, writing $13 = 1 + 4 + 4 + 4$ after decomposing
  $P \otimes Q = U \otimes V + (P - U) \otimes V + U \otimes (Q - V) + (P - U) \otimes (Q - V)$.
- **Discrepancy & counterexample**: Applying Cauchy–Schwarz / $(a + b + c + d)^2 \le 4(a^2 + b^2 +
  c^2 + d^2)$ to a four-term sum introduces an outer factor of $4$, yielding $4 \cdot 13 = 52$
  rather than $13$. In
  `Papers.arxiv_2402_10032.exists_counterexample_lemma_support_const_thirteen`
  (`PosteriorConcentration.lean`), taking $K = p = q = 1$, $\Phi_1 = \Psi_1 = U = V = [1]$, and
  $(P, Q) = ([3], [2]) \in \Upsilon(U, V)$ yields
  $\lVert \Sigma^{1/2} (P \otimes Q) \Sigma^{1/2} \rVert_{\mathrm{F}}^2 = 36 > 13$.
- **Formalization**:
  `Papers.arxiv_2402_10032.frobenius_norm_sq_sqrt_kronecker_sqrt_le_of_mem_posteriorSupport`
  (`PosteriorConcentration.lean`) proves the sharp pointwise bound with constant $52$.

### 4. Pointwise cumulant bound Eq. (20) in Step 3 (Section 4)

- **Source statement**: Section 4, Step 3 (Eq. (20)) invokes Lemma 4.4 with constant $13$ to assert
  that whenever $13 \omega^2 \nu^2 S^2 \le 1$ (Eq. (21), where
  $S = \sum_{j=1}^K \lVert \Phi_j \rVert_{\mathrm{op}} \lVert \Psi_j \rVert_{\mathrm{op}}$), every
  $(P, Q) \in \Upsilon(U, V)$ satisfies
  $\log \mathbb{E}\exp\big(\nu X^\top (P \otimes Q) X - \nu \mathbb{E}[X^\top (P \otimes Q) X]\big)
  \le 13 \omega^2 \nu^2 S^2$.
- **Discrepancy & counterexample**: Because the pointwise support bound is $52 S^2$ rather than
  $13 S^2$, a single pair $(P, Q) \in \Upsilon(U, V)$ can exceed $13 \omega^2 \nu^2 S^2$. In
  `Papers.arxiv_2402_10032.exists_counterexample_step3_exp_moment_bound`
  (`OperatorNormBound.lean`), taking $K = p = q = 1$, $\Phi_1 = \Psi_1 = U = V = [1]$,
  $(P, Q) = ([3], [2]) \in \Upsilon(U, V)$, $\omega = 1$, $\nu = 1/\sqrt{13}$ (so
  $13 \omega^2 \nu^2 S^2 = 1$), and $X$ taking values $0, \sqrt{2}, -\sqrt{2}$ with probabilities
  $1/2, 1/4, 1/4$ gives
  $\log \mathbb{E}\exp(\nu X^\top(P \otimes Q)X - \nu \mathbb{E}[X^\top(P \otimes Q)X]) =
  \log \cosh(6 / \sqrt{13}) > 1$.
- **Formalization**: Under the sharper admissibility condition $52 \omega^2 \nu^2 S^2 \le 1$,
  Assumption 2.3 applies pointwise on $\Upsilon(U, V)$ (with Orlicz sub-Gaussian exponential
  moment bounds established via Lemma B.3, `integral_exp_mul_le_of_psiOrliczNorm_two_le` in
  `OrliczSubgaussian.lean`), while sign-flip symmetry of the zero-centered truncated posterior
  (`integral_frobenius_norm_sq_sqrt_kronecker_sqrt_truncatedPosterior_le` in
  `PosteriorMoments.lean`) recovers the constant $13 S^2$ in expectation under $\rho_{U,V}$.

### 5. Omitted factor of `2` in Step 4 parameter optimization (Section 4) and Lemma 3.2

- **Source statement**: In Section 4, Step 4 (final bound), from
  $\nu \lVert \mathcal{R}(\widehat{\Sigma} - \Sigma) \rVert_{\mathrm{op}} \le 13 \omega^2 \nu^2 S^2
  + B$ with $\nu = \sqrt{B} / (\omega \sqrt{13} S)$ (where
  $B = \frac{1}{2n}(\alpha + \beta) + \frac{\log(4/\delta)}{n}$), the preprint concludes
  $\lVert \mathcal{R}(\widehat{\Sigma} - \Sigma) \rVert_{\mathrm{op}} \le \omega S \sqrt{13 B}$.
- **Discrepancy & counterexample**: Substituting $\nu = \sqrt{B} / (\omega \sqrt{13} S)$ into the
  right-hand side gives $13 \omega^2 \nu^2 S^2 + B = B + B = 2B$, and dividing $2B$ by $\nu$
  yields $2 \omega S \sqrt{13 B}$, twice the value written in the preprint. In
  `Papers.arxiv_2402_10032.exists_counterexample_step4_factor_two` (`MainResults.lean`),
  $(13 \omega^2 \nu^2 S^2 + B)/\nu = 2 \omega S \sqrt{13 B} > \omega S \sqrt{13 B}$ for every
  $\omega > 0$, $S > 0$, $B > 0$.
- **Formalization**: Combining the corrected Step 4 factor of $2$ with the expectation bound $13 S^2$
  (and admissibility $52 \omega^2 \nu^2 S^2 \le 1$ when $B \le 1$) gives the leading constant
  $5/2$ in Lemma 3.2 (`measureReal_l2_opNorm_rearrangement_sampleCov_sub_le` in
  `OperatorNormBound.lean`), and $4$ without marginal sign-flip cancellation
  (`measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_four_mul`).

### 6. Threshold constant `5` vs. `2` in Theorem 2.5 (Section 2)

- **Source statement**: Theorem 2.5 (Section 2) states the regularization threshold
  $\lambda \ge 2 \omega \big(\sum_{j=1}^K \lVert \Phi_j \rVert_{\mathrm{op}}
  \lVert \Psi_j \rVert_{\mathrm{op}}\big)
  \sqrt{\frac{13}{2n}(\max_j \mathtt{r}(\Phi_j)^2 + \max_j \mathtt{r}(\Psi_j)^2) +
  \frac{13 \log(4/\delta)}{n}}$.
- **Note**: Because Theorem 3.1 (Eq. (11)) requires
  $\lambda \ge 2 \lVert \mathcal{R}(\widehat{\Sigma} - \Sigma) \rVert_{\mathrm{op}}$ and the
  repaired operator-norm bound in Lemma 3.2 has leading constant $5/2$ (from Item 5 above),
  $2 \cdot (5/2) = 5$ replaces $2$.
- **Formalization**: `Papers.arxiv_2402_10032.measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le`
  and `Papers.arxiv_2402_10032.measureReal_frobenius_norm_sq_permutedNuclearLS_sub_lt`
  (`MainResults.lean`) prove Theorem 2.5 with leading constant $5$ (together with the corollaries
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_standardized`,
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_matrixModel`, and
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_rankOne`).

### 7. Reversed inequality direction in Appendix D (Eq. (43), Proof of Lemma 4.3)

- **Source statement**: In Appendix D (Proof of Lemma 4.3, Eq. (43)), the tail bound for the right
  Gaussian factor $Y \sim \mathcal{N}(0, \beta^{-1} I_{q^2})$ is written with $\le 1/4$ on the
  complement event:
  $\mathbb{P}\big(\lVert A_\Psi^{1/2} Y A_\Psi^{1/2} \rVert_{\mathrm{F}}^2 \le \frac{4}{\beta}
  (\sum_{j=1}^K \lVert \Phi_j \rVert_{\mathrm{op}} \mathrm{Tr}(\Psi_j))^2\big) \le 1/4$.
- **Discrepancy & counterexample**: By Markov's inequality, the probability that the squared
  Frobenius norm *exceeds* $4$ times its expectation is at most $1/4$, so the probability that it
  is *at most* that threshold is at least $3/4$. In
  `Papers.arxiv_2402_10032.exists_counterexample_appendix_f_ineq_direction` (`MainResults.lean`),
  taking $K = p = q = 1$, $\Phi_1 = \Psi_1 = [1]$, and $\beta = 1$ gives marginal probability at
  least $3/4 > 1/4$.
- **Formalization**: `Papers.arxiv_2402_10032.one_fourth_le_priorMeasure_real_posteriorSupport_zero`
  (`PosteriorPrior.lean`) proves the intended lower bound $\mu(\Upsilon(0, 0)) \ge 1/4$ via
  Markov's inequality on all three quadratic-form moments.

### 8. Proof-step adjustments in Appendices F and H (Lemmas B.1 and B.3)

- **Appendix F (Proof of Lemma B.1)**: The displayed decoupling step equates
  $4 \sum_{j \in \mathcal{I}} \sum_{k \in \mathcal{I}^c} \zeta_j^\top M_{jk} \zeta'_k +
  4 \sum_{j \in \mathcal{I}^c} \sum_{k \in \mathcal{I}} \zeta_j^\top M_{jk} \zeta'_k$ with
  $4 \sum_{j \neq k} \zeta_j^\top M_{jk} \zeta'_k$, omitting the off-diagonal within-block sums over
  $\{(j, k) \in \mathcal{I} \times \mathcal{I} : j \neq k\}$ and
  $\{(j, k) \in \mathcal{I}^c \times \mathcal{I}^c : j \neq k\}$. Both omitted sums also have
  conditional expectation zero, and applying conditional Jensen sequentially along the first and
  second coordinates (`Decoupling.lean`) recovers the full off-diagonal sum so Lemma B.1 holds as
  stated.
- **Appendix H (Proof of Lemma B.3)**: The $k = 2$ moment-splitting step in the source proof is
  repaired in `OrliczSubgaussian.lean` via a sharper layer-cake fourth-moment bound, so Lemma B.3
  (`integral_exp_mul_le_of_psiOrliczNorm_two_le`) holds verbatim as stated.

## Source & Attribution

- **Title**: *Dimension-free Structured Covariance Estimation*
- **Author(s)**: Nikita Puchkin, Maxim Rakhuba
- **Copyright**: Copyright © 2024 Nikita Puchkin, Maxim Rakhuba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10032 (`arXiv:2402.10032v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, propositions, theorems, and proofs
  in Sections 1–4 and Appendices A–H of `main_colt.tex` (`arXiv:2402.10032v1`), including the
  Van Loan–Pitsianis Kronecker rearrangement, the nuclear-norm penalized least-squares oracle
  inequality, Catoni–Audibert–Guiliano PAC-Bayes variational inequalities, de la Peña–Montgomery-Smith
  quadratic-form decoupling, Hanson–Wright / Orlicz sub-Gaussian concentration for structured
  matrix models, Gaussian prior/posterior KL and moment bounds, the dimension-free operator-norm
  bound, and the main Frobenius error rates.
- **Constant & statement repairs**: Minor constant/algebraic discrepancies in `arXiv:2402.10032v1`
  (notably the second branch `16 * sqrt 2 * (1 + ω_max) / log 2` in Proposition 2.4, the constant
  `52` vs. `13` in Lemma 4.4 / Appendix E, and the omitted factor of `2` in Section 4 Step 4,
  which shifts the leading threshold factor in Theorem 2.5 from `2` to `5`) are repaired in the
  formal statements and documented in `## Formalization Notes`.

## Module Map

All declarations are exported by `Papers/arxiv_2402_10032.lean` inside `namespace Papers.arxiv_2402_10032`:

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| `KroneckerRearrangement.lean` | Section 2 (Definition 2.1, Proposition 2.2), Lemma 4.1, Appendices A and C | `rearrangement`, `rearrangementInv`, `frobenius_norm_rearrangement`, `rank_rearrangement_sum_kronecker_le`, `opEffectiveRank`, `sampleCov`, `l2_opNorm_rearrangement_sampleCov_sub_eq_sSup` |
| `OracleInequality.lean` | Theorem 3.1 (Eq. (11)) | `nuclearPenalizedLSObj`, `isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold`, `nuclearPenalizedLS_oracle_inequality`, `nuclearPenalizedLS_rank_bound` |
| `PacBayes.lean` | Lemma 4.2 | `pacBayes_event_exists`, `pacBayes_variational_inequality`, `measureReal_pacBayes_variational_inequality_ge` |
| `Decoupling.lean` | Lemma B.1 (Eq. (30)), Appendix B (Step 4), Appendix F | `integral_convex_offDiagQuadForm_le_decoupled_of_indep`, `integral_exp_offDiagQuadForm_le_decoupled_of_indep`, `log_integral_exp_quadForm_stdGaussian_le_two_mul_trace` |
| `OrliczSubgaussian.lean` | Assumption 2.3 (Eq. (7)), Lemmas B.2 and B.3, Appendices G and H | `HasQuadFormExpMoment`, `hasQuadFormExpMoment_iff_standardized`, `HasQuadFormExpMoment.psiOrliczNorm_two_dotProduct_sq_le`, `integral_exp_mul_le_of_psiOrliczNorm_two_le` |
| `MatrixModelOrlicz.lean` | Proposition 2.4 (Eqs. (9)–(10)), Appendix B | `hasQuadFormExpMoment_sum_mul_transpose`, `hasQuadFormExpMoment_sum_mul_transpose_of_le` |
| `PosteriorPrior.lean` | Section 4 (Step 2, Eqs. (15)–(18)), Lemma 4.3, Appendix D | `priorLeft`, `priorRight`, `priorMeasure`, `priorAlpha`, `priorBeta`, `posteriorSupport`, `shiftedPrior`, `truncatedPosterior`, `one_fourth_le_priorMeasure_real_posteriorSupport_zero` |
| `PosteriorConcentration.lean` | Section 4 (Steps 3–4, Eq. (22)), Lemma 4.4, Appendix E | `toReal_klDiv_truncatedPosterior_le`, `frobenius_norm_sq_sqrt_kronecker_sqrt_le_of_mem_posteriorSupport`, `exists_counterexample_lemma_support_const_thirteen` |
| `PosteriorMoments.lean` | Section 4 (Step 3 marginal symmetry) | `truncatedPosterior_zero_map_neg_fst`, `truncatedPosterior_zero_map_neg_snd`, `integral_frobenius_norm_sq_sqrt_kronecker_sqrt_truncatedPosterior_le` |
| `OperatorNormBound.lean` | Lemma 3.2 (Eq. (13)), Section 4 (Steps 3–4) | `measureReal_l2_opNorm_rearrangement_sampleCov_sub_le`, `measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_four_mul`, `exists_counterexample_step3_exp_moment_bound` |
| `MainResults.lean` | Example 1.1, Eq. (6), Theorem 2.5, Remark 2.6 | `permutedNuclearLS`, `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le`, `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_matrixModel`, `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_rankOne`, `permutedNuclearLS_tuned_bound`, `exists_counterexample_ro_sigma_rank_eq`, `exists_counterexample_step4_factor_two`, `exists_counterexample_appendix_f_ineq_direction` |
