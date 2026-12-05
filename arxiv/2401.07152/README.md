# Inference for Synthetic Controls via Refined Placebo Tests

Lean 4 formalization of the mathematical theory of **Lihua Lei and Timothy Sudijono**, *Inference for Synthetic Controls via Refined Placebo Tests* (`arXiv:2401.07152v1`).

## Formalization Notes

The notes below record two boundary and quantifier discrepancies identified while formalizing Lihua Lei and Timothy Sudijono, *Inference for Synthetic Controls via Refined Placebo Tests* (`arXiv:2401.07152v1`, `main.tex`), together with their compiling Lean 4 counterexamples on synthetic control carriers and the sharp amended statements proved in the formalization.

---

### 1. Theorem 2.1(a): Strict Inequality $\alpha < \frac{1}{N-1}$ at the Boundary

#### Source location
- `main.tex`, Section 2.1, Theorem 2.1(a) (line 229), and Appendix B.2, Proof of Theorem 2.1 (lines 1001–1002); compare Section 5.1 (line 624).

#### Discrepancy description
Theorem 2.1(a) states that for $N \ge 3$:
$$\text{When } \alpha \le \frac{1}{N-1}, \quad \mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le \frac{1}{N}.$$
In the proof of Theorem 2.1(a) in Appendix B.2 (lines 1001–1002), the authors rule out $s = |\mathcal{S}| \ge 2$ strange units by substituting $s = 2$ into the key combinatorial inequality (Appendix B.2, Proof of Theorem 2.2):
$$(1 - \alpha)(N - 1)(N - 2) \le (N - 2)^2 \implies \alpha \ge \frac{1}{N - 1}.$$
Because $s = 2$ implies the weak inequality $\alpha \ge \frac{1}{N - 1}$, this contradicts the strict inequality $\alpha < \frac{1}{N - 1}$ (as stated later by the authors in Section 5.1, line 624: *"In particular, when $\alpha < 1/(N-1)$, all three choices have Type-I error controlled at $1/N$, as shown in Theorem 2.1"*), but does not rule out $s = 2$ at the boundary value $\alpha = \frac{1}{N - 1}$.

Indeed, at $\alpha = \frac{1}{N - 1}$ with $N = 4$ ($\alpha = \frac{1}{3}$), the Type-I error bound of Theorem 2.2 gives $f(4, 1/3) = \frac{1}{2}$ and $\frac{\lfloor 4 f(4, 1/3) \rfloor}{4} = \frac{2}{4} = \frac{1}{2} > \frac{1}{4}$. On a 4-unit synthetic control dataset with post-treatment control outcomes $(Y_0, Y_1, Y_2, Y_3) = (0, 5, 2, 3)$ (`counterexampleY4`), every 3-unit match $\{i, j, k\}$ leaves a single remaining donor unit $\{d\} = \{0, 1, 2, 3\} \setminus \{i, j, k\}$, so the unique synthetic control weight vector in the donor simplex assigns weight $1$ to unit $d$ and yields the post-treatment squared-error residual $R_{\{i,j,k\}; m} = (Y_m - Y_d)^2$ (`counterexampleR4`). Under these residuals:
- In $\{0, 1, 2\}$ (donor $d = 3$, $Y_3 = 3$), the residuals are $(9, 4, 1)$, so unit $0$ wins.
- In $\{0, 1, 3\}$ (donor $d = 2$, $Y_2 = 2$), the residuals are $(4, 9, 1)$, so unit $1$ wins.
- In $\{0, 2, 3\}$ (donor $d = 1$, $Y_1 = 5$), the residuals are $(25, 9, 4)$, so unit $0$ wins.
- In $\{1, 2, 3\}$ (donor $d = 0$, $Y_0 = 0$), the residuals are $(25, 4, 9)$, so unit $1$ wins.

Consequently, $p_{\mathrm{naive\text{-}LTO}}(0) = \frac{2}{6} = \frac{1}{3} = \alpha$ and $p_{\mathrm{naive\text{-}LTO}}(1) = \frac{2}{6} = \frac{1}{3} = \alpha$, so two of the $N = 4$ units reject at level $\alpha = \frac{1}{N - 1} = \frac{1}{3}$ and
$$\mathbb{P}_{H_0}\left(p_{\mathrm{naive\text{-}LTO}} \le \frac{1}{N - 1}\right) = \frac{2}{4} = \frac{1}{2} > \frac{1}{4} = \frac{1}{N}.$$

#### Lean counterexample and amended theorem
- **Counterexample (`Papers.arxiv_2401_07152.NaiveLTO`)**:
  `Papers.arxiv_2401_07152.SyntheticControl.exists_naiveLTOPValue_boundary_gt_one_div`
- **Amended theorem (`Papers.arxiv_2401_07152.NaiveLTO`)**:
  `Papers.arxiv_2401_07152.SyntheticControl.uniformRejectProb_naiveLTOPValue_le_one_div_of_lt` (proving $\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le \frac{1}{N}$ for all $N \ge 3$ and $\alpha < \frac{1}{N - 1}$).

---

### 2. Theorem 6.1: Existential Quantification over Twin-Paired Distributions vs. Arbitrary Tight Families $\mathcal{G}$

#### Source location
- `main.tex`, Section 6.3, Theorem 6.1 (lines 695–703), and Appendix B.6, Proof of Theorem 6.1 (lines 1257–1274).

#### Discrepancy description
In Theorem 6.1, the first claim quantifies universally over *"any tight collection of distributions $\mathcal{G}$ on $\mathbb{R}^{N \times T}$"* to establish uniform consistency of $p_{\mathrm{naive\text{-}LTO}}$:
$$\lim_{\eta \to \infty} \inf_{G \in \mathcal{G}, \tau \in \Gamma} \mathbb{P}_{G, \tau, H_{1, \eta}}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) = 1.$$
The second sentence of Theorem 6.1 (lines 697–703) then writes *"Furthermore, there exists infinitely many pairs $(G, \tau) \in \mathcal{G} \times \Gamma$ that do not vary with $\eta$ such that $\lim_{\eta \to \infty} \mathbb{P}_{G, \tau, H_{1, \eta}}(p_{\mathrm{app\text{-}placebo}} \le \alpha)$ equals $0$ if $N$ is even and is $\le 1/N$ if $N$ is odd."*

If $\mathcal{G}$ is an arbitrary prescribed tight collection of distributions (for example, the singleton tight collection $\mathcal{G} = \{\delta_0\}$ consisting of the point mass at the zero control panel $Y_{i,t}(0) = 0$), then $\mathcal{G}$ need not contain any distribution $G$ for which $p_{\mathrm{app\text{-}placebo}}$ has low power: on $Y_{i,t}(0) = 0$ with $N \ge 3$ and any $\tau \in \Gamma$, when unit $I$ is treated under $H_{1, \eta}$ ($\eta > 0$), unit $I$ has post-treatment RMSPE $R_I \ge \frac{\eta^2}{T - T_0} > 0$, whereas every untreated unit $i \neq I$ paired with an untreated donor $k \notin \{i, I\}$ has $R_i = 0 < R_I$, giving $p_{\mathrm{app\text{-}placebo}}(I) = 0 \le \alpha$ and power $1$ for all $\eta > 0$.

As the proof in Appendix B.6 (lines 1257–1274) makes clear, the second part of Theorem 6.1 constructs an infinite tight family of twin-paired control distributions $G$ (supported on panels with paired units $Y_{2j-1, t}(0) = Y_{2j, t}(0) = \tilde{Y}_{j,t}$ whose pre-treatment profiles are extreme points of their convex hull) and paired signal matrices $\tau \in \Gamma$ independent of $\eta$ for which every twin unit matches its twin with weight $1$, yielding $R_{2j-1} = R_{2j}$ and $p_{\mathrm{app\text{-}placebo}} \ge 1 / N$ whenever a twin unit is treated. (In Appendix B.6, lines 1264, 1266, and 1273, the source proof also contains minor typographical slips writing $p_{\mathrm{naive\text{-}LTO}}$ instead of $p_{\mathrm{app\text{-}placebo}}$ and writing $\mathbb{P}_{G, H_{1,\eta}}(p_{\mathrm{naive\text{-}LTO}} \ge 1/N) \le 1/N$ in place of $\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{app\text{-}placebo}} \le \alpha) \le 1/N$.)

#### Lean counterexample and amended theorem
- **Counterexample for arbitrary tight $\mathcal{G}$ (`Papers.arxiv_2401_07152.Consistency`)**:
  `Papers.arxiv_2401_07152.SyntheticControl.approxPlaceboUncondPower_dirac_zero_eq_one`
- **Amended theorems (`Papers.arxiv_2401_07152.Consistency`)**:
  `Papers.arxiv_2401_07152.SyntheticControl.approxPlaceboUncondPower_eq_zero_of_even`,
  `Papers.arxiv_2401_07152.SyntheticControl.approxPlaceboUncondPower_le_one_div`,
  `Papers.arxiv_2401_07152.SyntheticControl.isTightPanelFamily_twinDiracFamily`,
  `Papers.arxiv_2401_07152.SyntheticControl.infinite_twinDiracFamily`, and
  `Papers.arxiv_2401_07152.SyntheticControl.approxPlaceboUncondPower_twinDiracFamily` (constructing an infinite tight family of twin-paired distributions $G$ and signal matrices $\tau \in \Gamma$ independent of $\eta$ on which the approximate placebo test has power $0$ for even $N$ and power $\le 1/N$ for odd $N$ for all $\eta > 0$).

## Source & Attribution

- **Title**: *Inference for Synthetic Controls via Refined Placebo Tests*
- **Authors**: Lihua Lei and Timothy Sudijono
- **Source**: https://arxiv.org/abs/2401.07152 (`arXiv:2401.07152v1`, submitted 2025-04-19, updated 2025-04-22)
- **Copyright**: Copyright © 2025 Lihua Lei, Timothy Sudijono (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in the Disclaimer of Warranties and Limitation of Liability in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files in `Papers/arxiv-2401.07152/`, the umbrella module `Papers/arxiv-2401.07152.lean`, and the documentation files `Papers/arxiv-2401.07152/README.md` are an AI-generated mathematical formalization adapted from `arXiv:2401.07152v1`. The mathematical definitions, propositions, lemmas, and theorems have been translated into Lean 4 and verified mechanically. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All formal mathematical definitions, propositions, lemmas, and theorems across Sections 1–6 and Appendix B of `arXiv:2401.07152v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero conditional open-conjecture hypotheses:

- **Design-based synthetic control framework and standard placebo tests (Sections 1 & 2, Appendix B.1)**: potential outcomes panel $(Y_{i,t}(0), Y_{i,t}(1))$, sharp null hypothesis $H_0$, donor weight simplex and $V$-weighted quadratic covariate-matching objective, pre-treatment, post-treatment, and ratio Mean Square Prediction Error (RMSPE) statistics, exact and approximate (inexact) placebo $p$-values, finite-sample Type-I error formulas under uniform treatment assignment, and the impossibility theorem (Proposition B.1) showing that every conditionally finite-sample-valid non-randomized $p$-value has zero power against additive post-treatment alternatives when $\alpha < 1 / N$.
- **Leave-Two-Out (LTO) placebo tests and confidence regions (Sections 2.1, 2.2, 6.2 & Appendix B.2)**: 3-way Leave-Two-Out tournament residuals and packing bounds, the naive LTO $p$-value $p_{\mathrm{naive\text{-}LTO}}$, the strange-unit key combinatorial and quadratic inequalities, the finite-sample Type-I error bound $\lfloor N f(N, \alpha) \rfloor / N$ (Theorem 2.2) and small-$N\alpha$ guarantees (Theorem 2.1), the threshold-shifted improved LTO test $p_{\mathrm{powered\text{-}LTO}}(\alpha)$ (Theorem 2.3) and decision-monotonic rejection rule $I_\alpha$, and test-inversion confidence regions $\mathcal{C}_{1-\alpha}$ for postulated post-treatment effect trajectories (Section 6.2).
- **Non-uniform treatment assignments and sensitivity analysis (Section 3 & Appendix B.3)**: weighted LTO $p$-values $p_{\mathrm{w\text{-}LTO}}(\pi)$ for general assignment propensity vectors $\pi$, reduction to $p_{\mathrm{naive\text{-}LTO}}$ under uniform propensities, the cubic integer-programming Type-I error bound (Theorem 3.1), the closed-form Type-I error bound over Rosenbaum-style propensity box constraints $\pi_i \in [\frac{1}{\Gamma N}, \frac{\Gamma}{N}]$ for $\alpha \le 1/3$ and $\Gamma \le N / 4$ (Theorem 3.2), and the quadratic-programming reformulation $\pi^\top A \pi + 2\alpha \pi^\top e_I > \alpha$ for sensitivity threshold verification (Section 3.2).
- **Rank-sum and leave-$r$-out extensions (Section 5 & Appendices B.4, B.5, B.7)**: the rank-sum LTO $p$-value $p_{\mathrm{rs\text{-}LTO}}$, pointwise conservativeness $p_{\mathrm{naive\text{-}LTO}} \le p_{\mathrm{rs\text{-}LTO}}$, and Type-I error bound $(\lfloor (N - 1)\alpha \rfloor + 1) / N$ (Theorem 5.1); monotonicity of the binomial difference sequence $A_{N, r}(s) = \frac{1}{s}\left[\binom{N}{r+1} - \binom{N-s}{r+1}\right]$ (Lemma B.1); leave-$r$-out $p$-values $p_{\mathrm{LRO}}$ and $p_{\mathrm{rs\text{-}LRO}}$ with exact recovery of the LTO procedures at $r = 2$; and their general finite-sample Type-I error guarantees (Theorems 5.2 and 5.3).
- **Fixed-$N$ large-signal consistency vs. approximate placebo inconsistency (Section 6.3 & Appendix B.6)**: uniform consistency of $p_{\mathrm{naive\text{-}LTO}}$ as the signal scale $\eta \to \infty$ across tight families of control potential outcome distributions $\mathcal{G}$ and effect matrices $\tau \in \Gamma$, contrasted with the twin-unit inconsistency of $p_{\mathrm{app\text{-}placebo}}$ when $\alpha < 1 / N$ (Theorem 6.1).

Empirical and narrative components of the preprint—specifically Section 1.2 (California Proposition 99 empirical illustration), Section 4 (semisynthetic Monte Carlo power curves and numerical Gurobi sensitivity analyses on the California Proposition 99, Basque Country terrorism, and West German reunification datasets), Sections 6.1 and 6.4–6.5 (qualitative discussions of in-time placebos, few-cluster inference, and conformal / Jackknife+ literature), and Appendix A (literature survey tables of 31 applied synthetic control papers)—contain no formal theorems and are outside the scope of the Lean formalization.

## Section-to-Module Mapping

| Source section (`arXiv:2401.07152v1`) | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 1 & 2, Appendix B.1 | `Papers.arxiv_2401_07152.PlaceboSetup` | Potential outcomes panel, sharp null $H_0$, donor simplex, quadratic covariate-matching objective $\|X_I - X_0 W\|_V$, `scPredict`, pre/post/ratio RMSPE statistics, exact and approximate placebo $p$-values $p_{\mathrm{exact\text{-}placebo}}$ and $p_{\mathrm{app\text{-}placebo}}$, Proposition B.1, and core LTO residual/tournament definitions |
| Sections 2.1, 2.2, 6.2 & Appendix B.2 | `Papers.arxiv_2401_07152.NaiveLTO` | Strange-unit combinatorial inequality (Appendix B.2), Theorem 2.2, Theorem 2.1 and $N = 4$ boundary counterexample at $\alpha = 1/(N-1)$, Theorem 2.3, decision-monotonic rejection rule $I_\alpha$, and Section 6.2 confidence regions $\mathcal{C}_{1-\alpha}$ |
| Section 3 & Appendix B.3 | `Papers.arxiv_2401_07152.WeightedLTO` | Definition 3.1 ($p_{\mathrm{w\text{-}LTO}}(\pi)$), uniform reduction, Theorem 3.1, Theorem 3.2, and Section 3.2 quadratic programming equivalence |
| Section 5 & Appendices B.4, B.5, B.7 | `Papers.arxiv_2401_07152.Extensions` | Section 5.1 rank-sum LTO $p$-value and Theorem 5.1, Lemma B.1, Section 5.2 leave-$r$-out $p$-values $p_{\mathrm{LRO}}$ and $p_{\mathrm{rs\text{-}LRO}}$, $r = 2$ specialization lemmas, Theorem 5.2, and Theorem 5.3 |
| Section 6.3 & Appendix B.6 | `Papers.arxiv_2401_07152.Consistency` | Theorem 6.1: uniform fixed-$N$ consistency of $p_{\mathrm{naive\text{-}LTO}}$ over tight families $\mathcal{G}$ and twin-unit inconsistency of $p_{\mathrm{app\text{-}placebo}}$ for $\alpha < 1/N$ |
