# Formalization of `arXiv:2405.06261v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of V. Arvind Rameshwar and Anshoo Tandon,
*On Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
(`arXiv:2405.06261v4`, submitted 2025-03-25), strictly inside `namespace Papers.arxiv_2405_06261`
with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
- **Authors / Creators**: V. Arvind Rameshwar, Anshoo Tandon
- **Copyright**: Copyright © 2025 V. Arvind Rameshwar, Anshoo Tandon (retained under CC BY 4.0)
- **Source**: [arXiv:2405.06261v4](https://arxiv.org/abs/2405.06261) (`https://arxiv.org/abs/2405.06261`),
  arXiv `cs.CR` / `cs.IT` / `math.IT` (2025-03-25)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: Per CC BY 4.0 §5, the original work and this adaptation are provided
  "as-is" without warranties of any kind.
- **Adaptation notice**: AI-generated Lean 4 formalization and accompanying documentation adapted from
  the LaTeX source of `arXiv:2405.06261v4`; modifications translate definitions, theorem statements,
  and proofs into Lean 4, supply explicit boundary hypotheses where needed, and document verified
  source discrepancies and repairs in [Formalization Notes](#formalization-notes).
- **Non-endorsement notice**: No endorsement of this formalization by the original authors or arXiv is
  implied.

## Formalization Scope & Paper Coverage

All compiled mathematical sections and appendices (`prelim.tex`, `pseudo-user.tex`, `var.tex`,
`alg-clip.tex`, `app-lem-app1.tex`, `app-lem-app2.tex`, `app-varsens.tex`, `app-array-av.tex`, and
`varworst.tex`) are formalized in full under **standard Lean axioms** on canonical shared carriers
from `Mathlib`, `TauCeti` (`TauCeti.Probability.Distributions.Laplace.Basic`), and `PaperLib`
(`PaperLib.InformationTheory.DifferentialPrivacy.{Indistinguishability,LaplaceMechanism,ApproxComposition}`,
`PaperLib.Probability.PopoviciuVariance`). Four verified source discrepancies (with public
disproof theorems and sharp downstream repairs) are recorded in [Formalization Notes](#formalization-notes):

1. Proposition 2.1 (`prelim.tex:96-103`): exact for `d = 1`, refuted for `d = 2` on a genuine
   non-constant 2D query (`disproof_prop_esterror_dim_two`, `userSensitivity θ = Δ > 0`), and
   repaired via `prop_esterror_linf_repair` (`Δ ln(d/δ) / ε`) and `prop_esterror_l1_repair`
   (`d Δ ln(d/δ) / ε`).
2. Theorem 4.2 (`var.tex:29-40`, `varworst.tex:8`): reversed regime conditions in `var.tex:35-37`
   refuted by `disproof_varworst_literal_gt` and `disproof_varworst_literal_le`, and repaired in
   `thm_varworst` and `thm_varworst_of_le` matching Appendix E.
3. Baseline error display (`alg-clip.tex:40`) & Section 5 notes (`alg-clip.tex:67, 111, 151-154`):
   unconditional baseline error display refuted on `m 0 = ![1, 3]` (`disproof_eq_alg1_literal`),
   repaired via `eq_alg1_of_gt` and `gridBaselineError_eval`; grid selection uses `\argmin` per
   Algorithm 1; Proposition 5.1 (`prop_alg`) bounds post-suppression error by `≤ E` (strict `< E`
   witnessed by `strict_error_witness`).
4. Appendix D uniform-cap minimizer (`app-array-av.tex:39, 45-51, 103-143`): minimizer-in-`{m_ℓ}`
   refuted for `L = 2` (`disproof_uniformCap_argmin_L2`), repaired for `L ≥ 3`
   (`exists_uniformCap_argmin_mem_range`); Lemma 11.2 (`lem_sensconcave`) proved directly via
   partial fractions; `varSensitivity_clip_le_of_even` proved for all `L ≥ 1` with sharp odd-sum
   counterexample `disproof_varSensitivity_clip_le_of_odd`.

Section 6 (`numerics.tex`) reports empirical ITMS and synthetic numerical evaluations (Figures 1–8),
and Section 7 (`conclusion.tex`) contains prose conclusions; neither contains formal theorem claims.

## Module Architecture

- [Papers/arxiv_2405_06261.lean](Papers/arxiv_2405_06261/) — top-level export importing all six
  formalization modules.
- [Defs.lean](Papers/arxiv_2405_06261/Defs.lean) (`§2`, `prelim.tex`) — `GridDataset`, `Dataset`, neighbor relations
  (`UserNeighbors`, `GridUserNeighbors`) bridged to `InformationTheory.AdjacentDatasets`, user-level
  DP (`IsUserDP`, `IsGridUserDP`), `ℓ₁`-sensitivity (`userSensitivity`, `gridScalarSensitivity`),
  sample mean and variance estimators (`singleMean`, `singleVar`, `singleClippedMean`,
  `singleClippedVar`, `gridMean`, `gridVar`), Laplace mechanism (`thm_dp`, `thm_dp_userSensitivity`),
  parallel and adaptive composition (`thm_comp_pi`, `thm_comp_adaptive`, `thm_improvcomp_pi`,
  `thm_improvcomp_adaptive`, `cor_naive_pi`, `cor_naive_adaptive`), and `nonvacuity_prelim_laplace`.
- [LaplaceTail.lean](Papers/arxiv_2405_06261/LaplaceTail.lean) (`§2`, `prelim.tex:96-103`) — `prop_esterror_scalar`,
  `prop_esterror_dim_one`, `disproof_prop_esterror_dim_two`, `prop_esterror_linf_repair`, and
  `prop_esterror_l1_repair`.
- [VarianceSensitivity.lean](Papers/arxiv_2405_06261/VarianceSensitivity.lean) (`§3` & Apps. `A–C`, `pseudo-user.tex`,
  `app-lem-app1.tex`, `app-lem-app2.tex`, `app-varsens.tex`) — single-grid mean sensitivity
  (`gridScalarSensitivity_singleMean`, `userSensitivity_gridMean`), variance decomposition and
  extremal reduction (`lem_app1`, `lem_app2`), Popoviciu / exact variance sensitivity
  (`prop_varsens`, `cor_sensvaritem`), clipped count arrays (`clipCount`, `clipGridDataset`,
  `extendClipGridDataset`, `eq_muarrsens`, `lem_vararrsens`), baseline and clipped Laplace mechanisms
  (`baselineGridMechanism`, `clipGridMechanism`, `isUserDP_baseline_pi`, `isUserDP_clip_pi`), and
  `nonvacuity_varianceSensitivity`.
- [WorstCaseError.lean](Papers/arxiv_2405_06261/WorstCaseError.lean) (`§4` & App. `E`, `var.tex`, `varworst.tex`) —
  worst-case clipping bias metrics (`worstMeanClipError`, `worstVarClipError`), mean error theorem
  (`thm_meanworst`, `thm_meanworst_of_le`), Appendix E variance lemmas (`eq_app4`, `eq_app5`,
  `eq_app6`, `lem_app3`, `lem_app4`), counterexamples (`disproof_varworst_literal_gt`,
  `disproof_varworst_literal_le`), sharp repaired `thm_varworst` / `thm_varworst_of_le`, and
  `nonvacuity_worstCaseError`.
- [SpecialClipping.lean](Papers/arxiv_2405_06261/SpecialClipping.lean) (App. `D`, `app-array-av.tex`) — uniform-cap
  clipping `uniformCapClip`, mean sensitivity monotonicity (`meanSensitivity_clip_le`,
  `meanSensitivity_clip_le_general`), variance sensitivity curve concavity (`lem_sensconcave`),
  `L = 2` minimizer disproof (`disproof_uniformCap_argmin_L2`), `L ≥ 3` repair
  (`exists_uniformCap_argmin_mem_range`), even-sum variance sensitivity comparison
  (`varSensitivity_clip_le_of_even`), odd-sum sharpness (`disproof_varSensitivity_clip_le_of_odd`),
  and `nonvacuity_specialClipping`.
- [ClipUserAlgorithm.lean](Papers/arxiv_2405_06261/ClipUserAlgorithm.lean) (`§5`, `alg-clip.tex`) — expected `ℓ₁` Laplace
  error metric (`gridClippedTotalError`, `maxClippedTotalError`, `gridBaselineError`,
  `maxBaselineError`, `gridClippedTotalError_eq_eg`, `gridBaselineError_eq_eg`, `eq_alg1_of_gt`,
  `disproof_eq_alg1_literal`), terminating `Clip-User` (`clipUserStep`, `clipUserLoop`,
  `clipUserCounts`, `clipUserK`), Proposition 5.1 (`clipPostMechanism`, `prop_alg_of_le`,
  `prop_alg`), strict privacy/error witnesses (`strict_privacy_gain_witness`,
  `strict_error_witness`), pseudo-user post-clipping (`postPseudoMinGridError_le_post`,
  `postPseudoMaxError_le`, `strict_postPseudo_witness`), and `nonvacuity_clipUserAlgorithm`.

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source of
V. Arvind Rameshwar and Anshoo Tandon, *On Improving the Composition Privacy Loss in Differential
Privacy for Fixed Estimation Error* (`arXiv:2405.06261v4`, submitted 2025-03-25), together with
public counterexample theorems (proved under standard Lean axioms inside
`namespace Papers.arxiv_2405_06261`) and sharp repairs used in the downstream formalization.

---

### 1. Multidimensional `ℓ₁` Tail Bound in Proposition 2.1 (`prelim.tex:96-103`)

- **Source location**: `prelim.tex:96-103` (`arXiv:2405.06261v4`, Proposition 2.1).
- **Discrepancy**: The compiled statement asserts that for any $d$-dimensional query $\theta$ with
  $\ell_1$-sensitivity $\Delta$, $\varepsilon > 0$, and $\delta \in (0, 1]$, the independent
  Laplace mechanism $\mathcal{M}^{\mathrm{Lap}}(D)$ satisfies
  $$\Pr\bigl[\|\mathcal{M}^{\mathrm{Lap}}(D) - \theta(D)\|_1 \ge \tfrac{\Delta \ln(1/\delta)}{\varepsilon}\bigr] \le \delta.$$
  While exact for $d = 1$ (`prop_esterror_scalar`, `prop_esterror_dim_one`), the literal $\ell_1$
  bound fails for $d \ge 2$ whenever $\delta \in (0, 1)$. For $d = 2$ and threshold
  $t = \frac{\Delta \ln(1/\delta)}{\varepsilon} > 0$, the disjoint regions
  $\{|Y_1| \ge t\}$ and $(0, t) \times (t, \infty)$ both lie in $\{|Y_1| + |Y_2| \ge t\}$, yielding
  probability at least $\delta + \frac{1-\delta}{2}\cdot\frac{\delta}{2} > \delta$.
- **Public counterexample theorem**:
  `Papers.arxiv_2405_06261.disproof_prop_esterror_dim_two` (in `LaplaceTail.lean`), proving
  on `m = ![ ![1] ]`, `U = 1`, and the continuous non-constant 2D query
  `θ(D') = (Δ · D'_{0,0,0}, 0)` that `userSensitivity θ = Δ`, `laplaceMechanism θ (userSensitivity θ) ε`
  is `ε`-DP, and at `D ≡ 0`,
  $\delta < (\mathcal{M}^{\mathrm{Lap}}(D))\{\, y \in \mathbb{R}^2 : \Delta_\theta \ln(1/\delta)/\varepsilon \le \|y - \theta(D)\|_1 \,\}$
  for every $\Delta > 0$, $\varepsilon > 0$, and $\delta \in (0, 1)$.
- **Sharp repairs**:
  1. `prop_esterror_linf_repair`: for every $d \ge 1$, $\Delta > 0$, $\varepsilon > 0$, and
     $\delta \in (0, 1]$,
     $\Pr[\exists i,\; |Y_i - \theta(D)_i| \ge \Delta \ln(d/\delta)/\varepsilon] \le \delta$.
  2. `prop_esterror_l1_repair`: for every $d \ge 1$, $\Delta > 0$, $\varepsilon > 0$, and
     $\delta \in (0, 1]$,
     $\Pr[\|Y - \theta(D)\|_1 \ge d\,\Delta \ln(d/\delta)/\varepsilon] \le \delta$.

---

### 2. Reversed Regime Inequalities in Theorem 4.2 (`var.tex:29-40`, `varworst.tex:8`)

- **Source location**: `var.tex:29-40` (Theorem 4.2) and `varworst.tex:8`
  (`arXiv:2405.06261v4`).
- **Discrepancy**: In `var.tex:35-37`, the two branches of $\Delta^{\mathrm{Var}}_{\mathrm{worst}}$
  when $\sum_\ell \Gamma_\ell < \sum_\ell m_\ell$ are swapped: the expression
  $U^2 (\sum_\ell \Gamma_\ell)\sum_\ell (m_\ell - \Gamma_\ell) / (\sum_\ell m_\ell)^2$ is stated
  under $\sum_\ell m_\ell > 2 \sum_\ell \Gamma_\ell$, and the Popoviciu upper bound $U^2/4$
  (respectively $\frac{U^2}{4}(1 - 1/(\sum_\ell m_\ell)^2)$ for odd $\sum_\ell m_\ell$) is stated
  under $\sum_\ell m_\ell \le 2 \sum_\ell \Gamma_\ell$. Similarly, `varworst.tex:8` swaps the
  prose labels `(i)` and `(ii)` ($|A| \ge |A^c|$ vs. $|A| < |A^c|$), whereas `varworst.tex:16-18`
  and the remainder of Appendix E prove the true inequalities for $|A| = \sum_\ell \Gamma_\ell$ and
  $|A^c| = \sum_\ell (m_\ell - \Gamma_\ell)$: when $|A| \le |A^c|$ (i.e.,
  $2\sum_\ell \Gamma_\ell \le \sum_\ell m_\ell$), extremal $[0, U]$-assignments realize the full
  Popoviciu variance on the unclipped dataset while making the clipped variance zero; when
  $|A| > |A^c|$ (i.e., $\sum_\ell m_\ell < 2\sum_\ell \Gamma_\ell$), the worst-case clipping error
  is $U^2 (\sum_\ell \Gamma_\ell)(\sum_\ell m_\ell - \sum_\ell \Gamma_\ell)/(\sum_\ell m_\ell)^2$.
- **Public counterexample theorems**:
  - `Papers.arxiv_2405_06261.disproof_varworst_literal_gt` (in `WorstCaseError.lean`), with
    $L = 1$, $m = [4]$, $\Gamma = [1]$, $U = 1$ ($2\sum\Gamma = 2 < 4 = \sum m$): proves
    $\Delta^{\mathrm{Var}}_{\mathrm{worst}} = 1/4 > 3/16$.
  - `Papers.arxiv_2405_06261.disproof_varworst_literal_le` (in `WorstCaseError.lean`), with
    $L = 1$, $m = [4]$, $\Gamma = [3]$, $U = 1$ ($\sum m = 4 \le 6 = 2\sum\Gamma$, even total):
    proves $\Delta^{\mathrm{Var}}_{\mathrm{worst}} = 3/16 < 1/4$.
- **Sharp repair**: `thm_varworst` and `thm_varworst_of_le` establish the corrected regime split
  $\sum_\ell m_\ell < 2 \sum_\ell \Gamma_\ell$ versus $2 \sum_\ell \Gamma_\ell \le \sum_\ell m_\ell$,
  consistent with the Appendix E derivation (`varworst.tex:16-89`).

---

### 3. Baseline Error Formula and `Clip-User` Details (`alg-clip.tex:40, 67, 111, 151-154`)

- **Source location**: `alg-clip.tex:40`, with related notes at `alg-clip.tex:67`,
  `alg-clip.tex:111` (Algorithm 1), and `alg-clip.tex:151-154` (Proposition 5.1,
  `arXiv:2405.06261v4`).
- **Discrepancy**: The baseline error display at `alg-clip.tex:40` writes the baseline grid error
  $E_g^{\mathrm{base}}$ unconditionally as
  $$\frac{2 U m_g^\star}{\varepsilon \sum_\ell m_{g,\ell}} + \frac{2 U^2 m_g^\star (\sum_\ell m_{g,\ell} - m_g^\star)}{\varepsilon (\sum_\ell m_{g,\ell})^2},$$
  dropping the $2 m_g^\star < \sum_\ell m_{g,\ell}$ hypothesis from Proposition 3.1.
  Whenever $\sum_\ell m_{g,\ell} \le 2 m_g^\star$, the variance sensitivity equals $U^2/4$ (even) or
  $\frac{U^2}{4}(1 - 1/(\sum_\ell m_{g,\ell})^2)$ (odd), making the true error strictly larger.
- **Public counterexample theorem**:
  `Papers.arxiv_2405_06261.disproof_eq_alg1_literal` (in `ClipUserAlgorithm.lean`), on
  $G = 1$, $L = 2$, $m_0 = [1, 3]$, $U = 1$, $\varepsilon = 1$ ($\sum_\ell m_{0,\ell} = 4 \le 6 = 2 m_0^\star$),
  proving `gridBaselineError m 1 1 0 = 2 > 15/8`.
- **Sharp repair & related Section 5 notes**:
  - `eq_alg1_of_gt` proves the baseline error expression under $2 m_g^\star < \sum_\ell m_{g,\ell}$, and
    `gridBaselineError_eval` covers all branches of `prop_varsens`.
  - In `alg-clip.tex:67`, the display writes $\arg\max_{g \in \mathcal{G}_\ell} E_g(\ell)$,
    whereas Algorithm 1 (`alg-clip.tex:111`) chooses $\arg\min$. Our formalized step `clipUserStep`
    uses $\arg\min$ over `candidateGrids` (requiring $1 < |\mathcal{L}_g|$ so suppression never
    empties a grid).
  - In Proposition 5.1 (`alg-clip.tex:151-154`), the wording *"with a maximum worst-case error $E$"*
    holds as the upper bound $\le E$ (`prop_alg`), as shown by `strict_error_witness` where every
    grid's post-suppression error (`427 / 36` and `100 / 9`) is strictly below `E = 15`.

---

### 4. Uniform-Cap Minimizer Fails for `L = 2` (Appendix D, `app-array-av.tex:39, 45-51, 103-143`)

- **Source location**: `app-array-av.tex:45-51` (and surrounding lines `39` and `103-143`,
  `arXiv:2405.06261v4`).
- **Discrepancy**: Appendix D (`app-array-av.tex:45-51`) concludes from Lemma 11.2 that for
  uniform clipping caps $\Gamma_\ell = \min(k, m_\ell)$ with $k \in [\min_\ell m_\ell, \max_\ell m_\ell]$,
  a minimizer of variance sensitivity $\Delta_{\mathrm{Var}_{\mathrm{clip}}}$ always lies in
  $\{m_1, \dots, m_L\}$. That concavity argument requires intervals $[m_t, m_{t+1}]$ with
  $t + 3 \le L$ (so $L \ge 3$); when $L = 2$, an interior integer cap $m_1 < k < m_2$ can
  strictly outperform both endpoints $\{m_1, m_2\}$.
- **Public counterexample theorem**:
  `Papers.arxiv_2405_06261.disproof_uniformCap_argmin_L2` (in `SpecialClipping.lean`), on
  $L = 2$, $m = [1, 3]$, $U = 1$: both endpoints $k = 1$ and $k = 3$ have variance sensitivity
  $1/4$, whereas the interior cap $k = 2 \in [1, 3]$ achieves $2/9 < 1/4$.
- **Sharp repair & Appendix D proof notes**:
  - `exists_uniformCap_argmin_mem_range` proves that a minimizer in $\{m_\ell\}$ exists whenever
    $L \ge 3$ and $\forall \ell, 0 < m_\ell$.
  - At `app-array-av.tex:39`, the displayed second derivative of $b_1(m) = -m^2/(c_1 + c_2 m)^2$
    contains an algebraic typo $-2c_1(c_1 + m(c_2 - 3))/(c_1 + c_2 m)^4$ instead of
    $-2c_1(c_1 - 2c_2 m)/(c_1 + c_2 m)^4$; the concavity claim Lemma 11.2 itself is sound
    and is proved directly via partial fractions in `lem_sensconcave`.
  - In `app-array-av.tex:103-143` (notably `app-array-av.tex:129`, which assumes $j \ge 2$ when
    $j = 1$ can occur for $m_1 > m_2$), `varSensitivity_clip_le_of_even` proves the variance
    sensitivity comparison for all $L \ge 1$ under positive even total sample count;
    `disproof_varSensitivity_clip_le_of_odd` ($m = [1, 4], U = 1$: $1/4 > 6/25$) proves that
    evenness of $\sum_\ell m_\ell$ is necessary.
