# Understanding the Role of Equivariance in Self-supervised Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye,
Yisen Wang, and Stefanie Jegelka**, *"Understanding the Role of Equivariance in Self-supervised
Learning"* (`arXiv:2411.06508v1`).

## Formalization Notes

The notes below record verified statement discrepancies in the compiled LaTeX source of Yifei Wang,
Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, and Stefanie Jegelka, *"Understanding the Role of
Equivariance in Self-supervised Learning"* (`arXiv:2411.06508v1`), together with the corresponding
Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2411_06508`.

Routine formalization hypotheses (such as finite-alphabet measurability and domain bounds
$N_A \ge 1, N_C \ge 2$ ensuring $1 / N_A$ and $\ln(N_C - 1)$ are in-domain in Section 4.3,
Theorem 2, Part 2) are made explicit directly in theorem signatures and are not listed as source
discrepancies.

---

### 1. Section 5.2, Theorem 3 (`main.tex:328–331`): Gain Expression Over $\max$ vs. $\min$

- **Compiled source location (`arXiv:2411.06508v1`)**: Section 5.2, Theorem 3
  (`main.tex` lines 328–331).
- **Source statement**: For two transformation variables $A_1, A_2$,
  $I(A_1, A_2; C \mid Z) \ge \max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\}$, *"with a gain of
  $g = \max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$."*
- **Note**: By the chain rule for conditional mutual information,
  $$I(A_1, A_2; C \mid Z) = I(A_1; C \mid Z) + I(A_2; C \mid Z, A_1) = I(A_2; C \mid Z) + I(A_1; C \mid Z, A_2).$$
  Subtracting $\max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\}$ from this common sum yields the
  **minimum** of the two conditional increments,
  $$I(A_1, A_2; C \mid Z) - \max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} = \min\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\},$$
  whereas $\max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$ equals the gain over
  $\min\{I(A_1; C \mid Z), I(A_2; C \mid Z)\}$.
- **Lean counterexample & amended statements (`Papers/arxiv-2411.06508/MultivariateAndBounds.lean`)**:
  - Counterexample: `exists_multivariate_gain_sub_max_ne_max` constructs independent uniform
    Boolean variables $C, A_1, A_2$ with $Z = C \oplus A_1$, for which
    $I(A_1, A_2; C \mid Z) - \max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} = 0$, while
    $\max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\} = \ln 2 > 0$.
  - Amended statements: `max_condMutualInfoRVReal_le_pair`, `condMutualInfoRVReal_pair_sub_max`
    (gain over $\max$ equals $\min$), and `condMutualInfoRVReal_pair_sub_min` (gain over $\min$
    equals $\max$).

---

### 2. Section 5.3, Theorem 4 (`main.tex:360–367` and `542–552`): Sign of $I(X; A \mid C)$ and Following Remark

- **Compiled source location (`arXiv:2411.06508v1`)**: Section 5.3, Theorem 4
  (Eq. (4), `main.tex` lines 360–367) and Appendix A.5 (`main.tex` lines 542–552).
- **Source statement and derivation**: Equation (4) (`main.tex` line 363) displays
  $$I(Z; A) \le I(Z; C) - I(X; A \mid C),$$
  while the proof in Appendix A.5 (`main.tex` lines 545–550) derives
  $$I(Z; C) - I(Z; A) \ge I(Z; C; A) - I(Z; A) = -I(Z; A \mid C) \ge -I(X; A \mid C)$$
  by conditional data processing for $Z = F(X)$. Rearranging $I(Z; C) - I(Z; A) \ge -I(X; A \mid C)$
  yields a $+I(X; A \mid C)$ term on the right-hand side (equivalently,
  $I(Z; A) - I(X; A \mid C) \le I(Z; C)$, matching the prose interpretation in `main.tex` lines
  359–367 that $I(Z; A)$ minus the positive gap $I(X; A \mid C)$ lower-bounds $I(Z; C)$).
  In addition, the remark immediately after Theorem 4 (`main.tex` line 367) writes *"Because
  $I(X; A \mid C) = H(A \mid X, C)$ is a lower bound of $I(A; C \mid X)$"*; in fact
  $I(X; A \mid C) = H(A \mid C) - H(A \mid X, C)$, and when $A \perp C$ one has
  $I(X; A \mid C) = I(A; C \mid X) + I(X; A) \ge I(A; C \mid X)$ (an upper bound rather than a
  lower bound on $I(A; C \mid X)$).
- **Lean counterexamples & amended statements (`Papers/arxiv-2411.06508/MultivariateAndBounds.lean`)**:
  - Counterexamples:
    - `exists_counterexample_thm_lower_bound_published` exhibits independent uniform
      $(C, A) \in \mathrm{Bool}^2$ with $X = (C, A)$, on which $I(X; A \mid C) = \ln 2 > 0$ and the
      displayed inequality $I(Z; A) \le I(Z; C) - I(X; A \mid C)$ fails simultaneously for a
      constant encoder $Z_1 \equiv \mathrm{false}$ ($0 \not\le -\ln 2$), the projection encoder
      $Z_2 = A$ ($\ln 2 \not\le -\ln 2$), and the lossless encoder $Z_{\mathrm{id}} = X$
      ($\ln 2 \not\le 0$).
    - `exists_condMutualInfoRVReal_symm_eq` verifies on the same model ($A \perp C$) that
      $I(X; A \mid C) = \ln 2 \ne 0 = H(A \mid X, C)$ and
      $I(A; C \mid X) = 0 < \ln 2 = I(X; A \mid C)$.
  - Amended statements: `mutualInfoRV_det_le_class_add`, `mutualInfoRV_markov_le_class_add`, and
    `mutualInfoRV_condIndepFun_le_class_add` establish $I(Z; A) \le I(Z; C) + I(X; A \mid C)$ (and
    its difference form $I(Z; A) - I(X; A \mid C) \le I(Z; C)$) following the Appendix A.5
    co-information and conditional DPI proof; `condMutualInfoRVReal_eq_sub_condEntropyRVReal`,
    `condMutualInfoRVReal_swap_add_mutualInfo_eq_of_indepFun`, and
    `condMutualInfoRVReal_swap_le_of_indepFun` establish the exact remark identities under
    $A \perp C$.

---

### 3. Appendix C.1, Lemma 3 (`main.tex:680–683`) and Appendix C.2, Theorem 5 (`main.tex:688–695`): Expressiveness of the Predictive Family $\mathcal{V}$

- **Compiled source location (`arXiv:2411.06508v1`)**: Appendix C.1, Lemma 3
  (`main.tex` lines 680–683, citing Xu et al. 2020) and Appendix C.2, Theorem 5
  (`main.tex` lines 688–695).
- **Source statements**:
  - Lemma 3 states without qualification on the predictive family
    $\mathcal{V} \subseteq \Omega$ (Definition 1, `main.tex` lines 665–667): *"$I_{\mathcal{V}}(A \to B) = 0$
    iff $A$ and $B$ are independent variables."*
  - Theorem 5 deduces from $A \not\perp C \mid X$ and
    $A \not\perp C \mid Z$ over Figure 2 that
    $I_{\mathcal{V}}(C \to A \mid X) > 0$ and $I_{\mathcal{V}}(C \to A \mid Z) > 0$ hold almost
    surely, invoking the converse direction of Lemma 3.
- **Note**: In Xu et al. (ICLR 2020, Proposition 1), the forward implication
  $A \perp B \implies I_{\mathcal{V}}(A \to B) = 0$ holds for every predictive family $\mathcal{V}$
  satisfying optional ignorance, whereas the converse $I_{\mathcal{V}}(A \to B) = 0 \implies A \perp B$
  holds for the unconstrained family $\mathcal{V} = \Omega$ (and sufficiently expressive families)
  but not for arbitrary predictive families: for example, the family of all constant predictors
  $\mathcal{V}_{\mathrm{const}} = \{x \mapsto P : P \in \mathcal{P}(\mathcal{Y})\}$ satisfies
  Definition 1 (`main.tex` lines 665–667), yet satisfies
  $H_{\mathcal{V}_{\mathrm{const}}}(Y \mid X) = H_{\mathcal{V}_{\mathrm{const}}}(Y \mid \emptyset)$
  and hence $I_{\mathcal{V}_{\mathrm{const}}}(X \to Y) = 0$ and
  $I_{\mathcal{V}_{\mathrm{const}}}(C \to A \mid W) = 0$ for every joint law.
- **Lean counterexamples & amended statements**:
  - Counterexamples:
    - `exists_counterexample_vInfo_indep_converse` (`Papers/arxiv-2411.06508/MultivariateAndBounds.lean`)
      exhibits dependent Boolean variables $(A, B)$ (`¬ A ⟂ᵢ[P] B`) and the nonempty predictive
      family `constPredictiveFamily` (`IsPredictiveFamily V`, `marginalPredictiveEntropy V B P ≠ ∞`)
      for which $I_{\mathcal{V}}(A \to B) = 0$.
    - `exists_counterexample_explaining_away_vInfo_const` (`Papers/arxiv-2411.06508/CausalModel.lean`)
      constructs a strictly positive CPT family $K$ on `esslCausalGraph` whose Bayesian joint law is
      faithful to Figure 2 (so $A \perp C$, $A \not\perp C \mid X$, $A \not\perp C \mid Z$,
      $I(A; C \mid X) > 0$, and $I(A; C \mid Z) > 0$), yet under `constPredictiveFamily` both
      $I_{\mathcal{V}}(C \to A \mid X) = 0$ and $I_{\mathcal{V}}(C \to A \mid Z) = 0$.
  - Amended statements:
    - `vInfo_eq_zero_of_indepFun` proves $A \perp B \implies I_{\mathcal{V}}(A \to B) = 0$ for every
      predictive family $\mathcal{V}$;
    - `vInfo_univ_eq_zero_iff_indepFun` proves $I_{\Omega}(A \to B) = 0 \iff A \perp B$ for the
      universal predictive family $\Omega = \mathrm{Set.univ}$;
    - `explaining_away_vInfo_univ_ae` proves almost-everywhere strict positivity
      $I_{\Omega}(C \to A \mid X) > 0$ and $I_{\Omega}(C \to A \mid Z) > 0$ over `esslCausalGraph`
      for $\mathcal{V} = \Omega$.

## Source & Attribution

- **Title**: *Understanding the Role of Equivariance in Self-supervised Learning*
- **Author(s)**: Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, Stefanie Jegelka
- **Copyright**: Copyright © 2024 Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, Stefanie Jegelka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06508 (`arXiv:2411.06508v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv-2411.06508/` live inside `namespace Papers.arxiv_2411_06508`
and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems or unproved conjecture hypotheses.

- **Formalized scope**: Every mathematical definition, causal diagram, proposition, lemma, and
  theorem in `arXiv:2411.06508v1` — specifically Section 3 Proposition 1, Section 4.1 Figure 2,
  Section 4.1 Lemma 1 (and Eq. (2)), Appendix A.2 Lemma 2 (Koller–Friedman almost-everywhere
  faithfulness of discrete Bayesian networks), Section 4.1 Theorem 1, Section 4.2 design
  principles, Section 4.3 Theorem 2 (and Eq. (3)), Section 5.2 Theorem 3, Section 5.3 Theorem 4
  (and Eq. (4)), and Appendix C (Definitions 1–3, Lemma 3, Theorem 5, and Theorem 6). Section 3
  Proposition 1 models continuous feature spaces on `EuclideanSpace ℝ (Fin d)` while Sections 4–5
  and Appendix C formalize finite discrete random variables and `PMF` predictors (matching the
  discrete Shannon entropy formula $H(X) = -\mathbb{E}_{P(X)} \log P(X)$ in Section 3 and the
  finite CPT parameterization of Lemma 2).
- **Experimental sections**: Empirical ResNet-18 / ResNet-50 / EqResNet-18 training curves and
  accuracy tables on CIFAR-10, CIFAR-100, and Tiny-ImageNet-200 (Section 3 Figure 1, Section 4.1
  Figure 3, Section 4.2 Table 1, Section 5.3–5.4 Tables 2–3, Appendix B Figure 4 and Table 5, and
  the heuristic discussion of neural variational estimation in Appendix D) contain no mathematical
  theorem statements and are outside formalization scope.
- **Verified source discrepancies**: Minor statement discrepancies in Section 5.2 Theorem 3 (gain
  over $\max$ vs. $\min$), Section 5.3 Theorem 4 (sign of $I(X; A \mid C)$ in Eq. (4) relative to
  its Appendix A.5 proof, and the accompanying remark), and Appendix C Lemma 3 / Theorem 5
  (expressiveness requirement on the predictive family $\mathcal{V}$ for the converse of
  independence vanishing) are documented with compiling Lean counterexamples and amended theorems
  in `## Formalization Notes`.

## Paper-to-Lean Module Mapping

| Source section / item (`arXiv:2411.06508v1`) | Lean module | Key declarations (`Papers.arxiv_2411_06508.*`) |
|:--- |:--- |:--- |
| Section 3, Proposition 1 & Appendix A.1 | `Papers/arxiv-2411.06508/CausalModel.lean` | `directConcat`, `dcProjectionEncoder`, `dcProjectionEncoder_directConcat`, `useless_equivariance_directConcat`, `prob_classifier_eq_inv_card_of_indepFun_uniform`, `toReal_mutualInfoRV_dcProjectionEncoder_emb`, `exists_useless_equivariance_witness` |
| Section 4.1, Figure 2 & Footnote 2 | `Papers/arxiv-2411.06508/CausalModel.lean` | `ESSLNode`, `esslCausalGraph`, `isAcyclic_esslCausalGraph`, `dSeparated_esslCausalGraph_augVar_classVar_empty`, `not_dSeparated_esslCausalGraph_augVar_classVar_augInput`, `not_dSeparated_esslCausalGraph_augVar_classVar_repr` |
| Appendix A.2, Lemma 2 & Section 4.1, Lemma 1 (Eq. (2)) | `Papers/arxiv-2411.06508/CausalModel.lean` | `volume_isOpenSimplexProd_esslCausalGraph_pos`, `volume_not_isFaithful_esslCausalGraph_eq_zero`, `ae_isFaithful_esslCausalGraph`, `explaining_away_essl_ae` |
| Section 4.1, Theorem 1 & Appendix A.3 | `Papers/arxiv-2411.06508/CausalModel.lean` | `toReal_mutualInfoRV_append_injective`, `toReal_mutualInfoRV_lt_append_of_pos`, `toReal_mutualInfoRV_le_append_right`, `class_features_improve_equivariant_prediction_ae`, `class_features_improve_equivariant_prediction_equiv_ae` |
| Section 4.2, Principles I–III | `Papers/arxiv-2411.06508/CausalModel.lean` | `condEntropyRVReal_aug_directConcat_eq_zero`, `condMutualInfoRVReal_aug_directConcat_eq_zero`, `pos_condEntropyRVReal_of_pos_synergy`, `condMutualInfoRVReal_eq_zero_of_class_det`, `not_dSeparated_esslCausalGraph_augVar_styleVar_augInput` |
| Section 4.3, Eq. (3), Theorem 2 & Appendix A.4 | `Papers/arxiv-2411.06508/AdditiveModel.lean` | `additiveProbMeasure`, `additiveMixRV`, `additiveLowerBound`, `condMutualInfoRVReal_additiveMix_eq`, `condMutualInfoRVReal_additiveMix_le_one`, `condMutualInfoRVReal_additiveMix_eq_one_iff`, `additiveLowerBound_le_condMutualInfoRVReal`, `additiveLowerBound_strictMono_left`, `tendsto_additiveLowerBound_atTop` |
| Section 5.2, Theorem 3 | `Papers/arxiv-2411.06508/MultivariateAndBounds.lean` | `condMutualInfoRVReal_pair_eq_add_left`, `max_condMutualInfoRVReal_le_pair`, `condMutualInfoRVReal_pair_sub_max`, `condMutualInfoRVReal_pair_sub_min`, `condMutualInfoRVReal_coord_le_pi`, `condMutualInfoRVReal_pi_fin`, `exists_multivariate_gain_sub_max_ne_max` |
| Section 5.3, Theorem 4 (Eq. (4)), Remark & Appendix A.5 | `Papers/arxiv-2411.06508/MultivariateAndBounds.lean` | `shannonCoInfoRVReal`, `condMutualInfoRVReal_comp_fst_le`, `mutualInfoRV_det_le_class_add`, `mutualInfoRV_markov_le_class_add`, `mutualInfoRV_condIndepFun_le_class_add`, `exists_counterexample_thm_lower_bound_published`, `condMutualInfoRVReal_swap_le_of_indepFun`, `exists_condMutualInfoRVReal_symm_eq` |
| Appendix C (Definitions 1–3, Lemma 3, Theorem 5, Theorem 6) | `Papers/arxiv-2411.06508/MultivariateAndBounds.lean`, `Papers/arxiv-2411.06508/CausalModel.lean` | `vInfo_eq_zero_of_indepFun`, `vInfo_univ_eq_zero_iff_indepFun`, `exists_counterexample_vInfo_indep_converse`, `explaining_away_vInfo_univ_ae`, `exists_counterexample_explaining_away_vInfo_const`, `class_features_improve_vInfo`, `class_features_improve_vInfo_univ` |

## Reusable Upstream Foundations Added

Paper-independent mathematical foundations developed for this formalization reside in `PaperLib/`:

- `PaperLib/InformationTheory/Entropy/PredictiveInformation.lean`: predictive families satisfying
  optional ignorance, conditional and marginal predictive $\mathcal{V}$-entropies, predictive and
  conditional predictive $\mathcal{V}$-information (Xu–Zhao–Song–Ermon 2020), independence
  vanishing, universal-family equivalence with Shannon mutual information, reparameterization
  invariance, and constant-family sharpness witnesses.
- `PaperLib/Probability/GraphicalModel/DsepCompleteness.lean` and
  `PaperLib/Probability/GraphicalModel/Faithfulness.lean`: completeness of d-separation via noisy
  active-trail Bayesian networks and Koller–Friedman almost-everywhere faithfulness of Bayesian
  networks (Lebesgue measure zero of unfaithful CPT parameterizations and almost-everywhere
  faithfulness on the open product of probability simplices).
