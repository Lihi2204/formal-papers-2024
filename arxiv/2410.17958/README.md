# Lower Bounds for Convexity Testing (`arXiv:2410.17958`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Lower Bounds for Convexity Testing** by Xi Chen, Anindya De,
Shivam Nadimpalli, Rocco A. Servedio, and Erik Waingarten (`arXiv:2410.17958`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lower Bounds for Convexity Testing*
- **Author(s)**: Xi Chen, Anindya De, Shivam Nadimpalli, Rocco A. Servedio, Erik Waingarten
- **Copyright**: Copyright © 2024 Xi Chen, Anindya De, Shivam Nadimpalli, Rocco A. Servedio, Erik Waingarten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17958 (`arXiv:2410.17958v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All definitions and theorems of `arXiv:2410.17958` are formalized inside
`namespace Papers.arxiv_2410_17958` and re-exported through `Papers/arxiv_2410_17958.lean`:

| Section | Source Results | Module(s) | Main Declarations |
| :--- | :--- | :--- | :--- |
| §1 Introduction | Theorems 1, 2, 3 & Adaptive Corollary | `OneSidedAdaptiveMain.lean`, `Tolerant.lean`, `TwoSidedNonAdaptive.lean` | `oneSided_adaptive_lower_bound`, `tolerant_nonadaptive_lower_bound`, `twoSided_nonadaptive_lower_bound`, `twoSided_adaptive_lower_bound` |
| §2 Preliminaries | Lemma 4, Propositions 5 & 6, Yao's Principle | `Defs.lean`, `Yao.lean`, `Prelims.lean`, `PrelimsHaar.lean` | `Pconv`, `distToConvex`, `spherical_cap`, `gaussian_tail_lower`, `gaussian_tail_upper`, `chiSquared_upper_tail`, `chiSquared_lower_tail`, `yao_minimax`, `yao_two_distributions` |
| §3 Nazarov's Construction | Lemmas 7–11 | `Nazarov.lean`, `NazarovConcentration.lean` | `nazarovRadius_asymptotic`, `prob_mem_nazarovHighDegreeFlaps_le`, `unique_expected_volume_lb_adaptive`, `nazarovUniqueUnion_concentration`, `flaps_vs_dog_ears` |
| §4 Adaptive One-Sided Lower Bound | Lemmas 12–18, Claims 15–16, Theorem 1 | `OneSidedAdaptiveDist.lean`, `OneSidedAdaptive.lean`, `OneSidedAdaptiveEv1.lean`, `OneSidedAdaptiveSim.lean`, `OneSidedAdaptiveMain.lean` | `oneSided_lem_distance`, `oneSided_lem_p_enough`, `oneSided_lem_reject_and_E2`, `oneSided_lem_ev1`, `final_lemma_sim_b_zero`, `oneSided_lem_ev3`, `oneSided_adaptive_lower_bound` |
| §5 Tolerant Non-Adaptive Lower Bound | Propositions 21–22 & 31, Notation 23, Lemmas 24–27, Theorem 2 | `TolerantDist.lean`, `TolerantNoDist.lean`, `TolerantIndist.lean`, `Tolerant.lean` | `prop_tolerant_yes_distance`, `prop_tolerant_no_distance`, `bad_is_the_only_way_to_distinguish`, `tolerant_lem_xyfar`, `bivariate_gaussian_tail`, `bad_is_unlikely`, `tolerant_nonadaptive_lower_bound` |
| §6 Two-Sided Non-Adaptive Lower Bound | Propositions 32a–c & 35, Fact 33, Theorem 33, Lemmas 34 & 37–38, Corollary 36, Theorem 3 | `EsseenSmoothing.lean`, `BerryEsseen.lean`, `Johnstone.lean`, `TwoSidedMoments.lean`, `TwoSidedMollifier.lean`, `TwoSidedDist.lean`, `TwoSidedNoDist.lean`, `TwoSidedLindeberg.lean`, `TwoSidedNonAdaptive.lean` | `prop_matchmoments`, `prop_negsupport`, `prop_simplepro`, `multivariate_taylor`, `berry_esseen`, `chiSquared_johnstone_tail`, `product_mollifier`, `cor_yesconvex`, `lem_nofarfromconvex`, `lem_badunlikely`, `twoSided_nonadaptive_lower_bound` |

## Formalization Notes

Three minor expositional points in intermediate auxiliary statements of `arXiv:2410.17958` are
accompanied by public compiling witnesses under standard Lean axioms together with the sharp
statements used in the downstream proofs:

1. **Asymptotic growth $q(n) \to \infty$ in Lemma 15 (`lem:ev1`,
   `sections/one-sided-adaptive-2.tex:483-488, 723`, `arXiv:2410.17958`)**:
   In the proof of Lemma 15, the probability that a query lands in $\bigcup_{|T| \ge q+1} F_T$ is
   bounded by $(2 c_1)^q / q! = o_n(1)$ (`one-sided-adaptive-2.tex:723`). For fixed constant
   $q = 1$, $(2 c_1)^1 / 1! = \Theta(1)$ does not vanish as $n \to \infty$:
   `Papers.arxiv_2410_17958.counterexample_lem_ev1_q_eq_one` exhibits a $1$-query deterministic
   one-sided algorithm on $\mathbb{R}^{2n}$ violating `eventE1 1` with uniformly positive
   probability for all $n \ge 90000$. In `Papers.arxiv_2410_17958.oneSided_lem_ev1`, adding the
   intended asymptotic regime $q(n) \to \infty$ (with $q(n) \le n^{1/20}$, instantiated at
   $q(n) = \lfloor n^{1/20} \rfloor$ in Theorem 1) establishes $\Pr[\mathcal{E}_1(\boldsymbol{f})] =
   1 - o_n(1)$ and yields **Theorem 1** (`Papers.arxiv_2410_17958.oneSided_adaptive_lower_bound`)
   without change.

2. **Action-band conditioning in Lemma 18 (`lem:final-lemma-sim`,
   `sections/one-sided-adaptive-2.tex:786-842`, `arXiv:2410.17958`)**:
   Lemma 18 is stated uniformly over $b \in \{0, 1\}$ for arbitrary $x_A, y_A \in \mathbb{R}^n$ with
   $\|x_A\|, \|y_A\| \le \sqrt{2n}$ and $\|x_A - y_A\| \le 1000 \sqrt{q} n^{1/4}$. When $b = 1$,
   $y_A = 0$, and $x_A = e_0$, the conditioning event $|\langle \boldsymbol{v}, x_A \rangle| >
   \sqrt{n}/2$ has positive probability while $|\langle \boldsymbol{v}, y_A \rangle| = 0 \le
   \sqrt{n}/2$ holds deterministically, so the conditional disagreement probability equals $1$
   (`Papers.arxiv_2410_17958.counterexample_final_lemma_sim_b_eq_one`). As noted in the paper's
   own proof of Lemma 16 (`one-sided-adaptive-2.tex:595-611`), the online simulation conditions on
   $b = 0$ at accepted queries ($x \in \boldsymbol{f} \implies |\langle \boldsymbol{v}^i, x_A
   \rangle| > \sqrt{n}/2$ fails only outside the flap, and inside the flap a $1$-response forces
   $|\langle \boldsymbol{v}^i, x_A \rangle| > \sqrt{n}/2$, whereas the $b = 0$ conditioning event
   has probability $\ge 1 - 2 e^{-1/16} = \Omega(1)$ for all $\|x_A\| \le \sqrt{2n}$). Both the
   unconditional two-point crossing bound (`Papers.arxiv_2410_17958.final_lemma_sim_two_point`)
   and the $b = 0$ conditional bound (`Papers.arxiv_2410_17958.final_lemma_sim_b_zero`) hold in
   full generality and establish Lemma 16 (`Papers.arxiv_2410_17958.oneSided_lem_ev3`) and
   **Theorem 1**.

3. **Variance exponent in the Berry–Esseen recall (`thm:be`,
   `sections/two-sided-nonadaptive.tex:84-93`, `arXiv:2410.17958`)**:
   In `two-sided-nonadaptive.tex:92`, the denominator of the recalled Berry–Esseen bound (Theorem
   33, citing [Fel68]) is typeset as $\sqrt{\sum_{j=1}^n \sigma_j^2}$ rather than the
   scale-invariant $(\sum_{j=1}^n \sigma_j^2)^{3/2}$. Rescaling a centered asymmetric two-point
   distribution by $\lambda \to 0^+$ sends $\mathbb{E}[|X_1|^3] / \sqrt{\sigma_1^2} \to 0$ while
   keeping $|\Pr[X_1 \le 0] - \Phi(0)| = 1/6$
   (`Papers.arxiv_2410_17958.counterexample_berry_esseen_literal_sqrt`). We prove the sharp
   $(\sum_{j=1}^n \sigma_j^2)^{3/2}$ Berry–Esseen inequality from scratch in
   `Papers.arxiv_2410_17958.berry_esseen`, and apply it to the $\sqrt{n}$-normalized score vector
   $S'_t = \sqrt{n}(\sum_{j=1}^n w_j \langle a^{(j)}, x_t \rangle^2 - \mu)$ (which preserves the
   membership sign $S_t \le 0 \iff S'_t \le 0$ on `twoSidedSet` while matching both the
   $n^{-(\ell - 1)/2}$ Lindeberg remainder in `two-sided-nonadaptive.tex:411` and unit-order
   variance $\sum_j \sigma_j^2 = \Omega(1)$ for $\|x_t\|^2 \ge n/2$) to prove **Theorem 3**
   (`Papers.arxiv_2410_17958.twoSided_nonadaptive_lower_bound`).
