# First order of the renewal covering of the natural numbers (`arXiv:2405.05793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alberto M. Campos, *"First order of the renewal covering of the natural
numbers"* (`arXiv:2405.05793v1`), establishing the first-order strong law of large numbers
$P_n / (n \ln n) \to 1$ almost surely (Theorem 1) and the asymptotic generator-counting inversion
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *First order of the renewal covering of the natural numbers*
- **Author(s)**: Alberto M. Campos
- **Copyright**: Copyright © 2024 Alberto M. Campos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05793 (`arXiv:2405.05793v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1 (Section 1, `main.tex:144–149`) on distributional convergence of $(P_n - n \ln n - n \ln \ln n)/n$ is stated as an explicit predicate `Papers.arxiv_2405_05793.secondOrderFluctuationConjecture` / `Papers.arxiv_2405_05793.SecondOrderFluctuationConjectureStatement` in `Papers/arxiv_2405_05793/Defs.lean` and is never assumed as an axiom.

## Scope

- All compiled definitions, lemmas, propositions, corollaries, and theorems of `main.tex` are
  formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including
  canonical realizations of the process via Ionescu–Tulcea trajectory kernels
  (`renewalCoveringMeasure` on `ℕ → ℕ` and `canonicalRenewalCoveringMeasure` on `IncreasingNatSeq`)
  proving joint non-vacuity of `IsRenewalCoveringProcess`.

## Formalization Notes

- **Two-sided geometric Chernoff bound (Proposition 1, `main.tex:228–232`, `arXiv:2405.05793v1`)**:
  Proposition 1 states
  $\mathbb{P}(|\sum_{k=1}^n G_k - n/p| > \varepsilon n) \le \exp(-n \mathcal{I}(\varepsilon))$
  for $p \in [0, 1]$ without a prefactor or asymptotic threshold $n \ge n_0$. Even for interior
  parameters $p \in (0, 1)$, the unprefactored all-$n$ bound fails at $n = 1$ (for instance at
  $p = 2/3$ and $\varepsilon = 1/4$, where every integer $k$ satisfies $|k - 3/2| \ge 1/2 > 1/4$,
  giving left-hand probability $1 > \exp(-I)$ for every $I > 0$). This counterexample is formalized
  under standard Lean axioms in `Papers.arxiv_2405_05793.shiftedGeo_chernoff_literal_counterexample`
  and `Papers.arxiv_2405_05793.not_exists_shiftedGeo_sum_chernoff_without_prefactor`
  (`ShiftedGeometric.lean`). The sharp repaired statements for $p \ne 0$—with prefactor $2$ for all
  $n \in \mathbb{N}$ (`Papers.arxiv_2405_05793.shiftedGeo_sum_chernoff_two_sided`) and
  prefactor-free for $n \ge n_0$ (`Papers.arxiv_2405_05793.shiftedGeo_sum_chernoff_eventually`)—are
  proved in `ShiftedGeometric.lean` and supply all downstream Borel–Cantelli applications.
- **Proof and statement adjustments preserving all main results**:
  - For Lemma 2 (`main.tex:220–225`, `arXiv:2405.05793v1`), the finite-horizon upper bound
    `Papers.arxiv_2405_05793.prob_lam_ge_and_sum_gaps_ge_le` is proved by induction for $p \ne 0$
    first and implies Lemma 3 (`prob_forall_le_lam_eq_zero`), from which the indicator stochastic
    domination `isStochasticallyDominated_ind_forall_ge_sum_gaps` follows without circularity
    (`Domination.lean`).
  - In Proposition 4 (the unlabelled quenched McDiarmid proposition, `main.tex:506–511`,
    `arXiv:2405.05793v1`), the literal statement places $\forall n > n_0$ inside the bad-event
    probability; the formalization proves both the sharp high-probability tail bound
    (`quenched_mcdiarmid_concentration`, `quenched_mcdiarmid_concentration_compl`) and the literal
    weaker inequality (`quenched_mcdiarmid_concentration_literal`) in `QuenchedConcentration.lean`.
  - In Proposition 5 (`main.tex:565–582`, `arXiv:2405.05793v1`), the missing quantifiers
    $\forall \varepsilon > 0,\, \exists n_0$ match Equation (5) (`main.tex:163–166`), and the
    reversed inequality `< 1 - \varepsilon` at `main.tex:580` is corrected to `> 1 - \varepsilon`
    (with both strict and non-strict variants proved). Moreover, in Lemma 6 and Proposition 5,
    Equation (24) (`main.tex:478–484`) writes the annealed deviation probability as a mixture of
    independent quenched sums $S_n(\gamma)$ against the joint law of $(\lambda_1, \dots, \lambda_n)$,
    whereas $\lambda_k$ is generated adaptively from $(P_1, \dots, P_k)$ and
    $P_n = 2 + \sum_{k=1}^{n-1} (P_{k+1} - P_k)$ sums $n - 1$ step gaps; both Lemma 6 and
    Proposition 5 are proved directly by adapted filtration conditioning on
    $\mathcal{F}_{k-1} = \sigma(P_1, \dots, P_k)$ via predictable variance stopping
    (`varStoppedGapSum` in `Concentration.lean`) and predictable logarithmic truncation with
    Azuma–Hoeffding (`TailConcentration.lean`), avoiding the independent-mixture identity.

## Module Architecture

| Module | Contents & Corresponding Paper Sections |
| :--- | :--- |
| [Papers/arxiv_2405_05793.lean](Papers/arxiv_2405_05793/) | Top-level umbrella re-exporting all modules of the formalization. |
| [Defs.lean](Papers/arxiv_2405_05793/Defs.lean) | Ceiling interpolation `seqCeil`, `IsSlowlyVaryingSeq` ($\mathrm{SV}_0$), parameter products `lamPrefix`/`lam`/`lamReal`/`lamCeil`, `IsRenewalCoveringProcess`, canonical path space `IncreasingNatSeq`, and Conjecture 1. |
| [SlowlyVaryingSequences.lean](Papers/arxiv_2405_05793/SlowlyVaryingSequences.lean) | Slow variation ($\mathrm{SV}_0$) closure properties, Karamata asymptotics (Proposition 2), quantitative discrete Karamata bounds, and logarithmic power crossings (`main.tex:644–646`). |
| [ShiftedGeometric.lean](Papers/arxiv_2405_05793/ShiftedGeometric.lean) | Extension of `ProbabilityTheory.shiftedGeometricMeasure` (`PaperLib.Probability.Concentration.GeometricSum`) with variance, exact-domain MGF/CGF, stochastic monotonicity, sharp Chernoff bounds (Proposition 1), Borel–Cantelli strong law, and prefactor counterexamples. |
| [Model.lean](Papers/arxiv_2405_05793/Model.lean) | Parameter bounds, conditional step law, and canonical Ionescu–Tulcea realizations `renewalCoveringMeasure` and `canonicalRenewalCoveringMeasure`. |
| [Conditioning.lean](Papers/arxiv_2405_05793/Conditioning.lean) | Bernoulli sieve construction (`sieveWaitingTime_hasLaw_shiftedGeometricMeasure`) and history-filtration (`prefixFiltration`) `lintegral`/`integral`/`condExp` conditioning API. |
| [Domination.lean](Papers/arxiv_2405_05793/Domination.lean) | Conditional stochastic domination (Lemma 1, Lemma 2), $\lambda_n \to 0$ a.s. (Lemma 3), and superlinear growth $P_n > C n$ a.s. (Lemma 4). |
| [QuenchedConcentration.lean](Papers/arxiv_2405_05793/QuenchedConcentration.lean) | Quenched Chebyshev (Equation (23)) and McDiarmid concentration (Proposition 4, `main.tex:506–558`) for independent shifted geometric sums via `truncGap`. |
| [Tightness.lean](Papers/arxiv_2405_05793/Tightness.lean) | Slow variation and ratio tightness (Lemma 5, Corollary 1), and high-probability Karamata summation and polynomial growth bounds (Proposition 3, Corollary 2). |
| [Concentration.lean](Papers/arxiv_2405_05793/Concentration.lean) | Filtered step-observable helpers, predictable-variance-stopped martingale `varStoppedGapSum`, and annealed $L^2$ Chebyshev concentration (Lemma 6). |
| [TailConcentration.lean](Papers/arxiv_2405_05793/TailConcentration.lean) | Uniform-in-tail annealed concentration around $\sum_{k=1}^n \lambda_k^{-1}$ via predictable truncation and Azuma–Hoeffding (Proposition 5, Equation (5)). |
| [OnionBounds.lean](Papers/arxiv_2405_05793/OnionBounds.lean) | Deterministic prefix-tail splitting, Mean Value Theorem step-product estimates, non-persistence outside $(1 \pm \varepsilon) n \log n$, onion-layer blocking (Figure 1), and generator counting inversion (`main.tex:138`). |
| [MainTheorem.lean](Papers/arxiv_2405_05793/MainTheorem.lean) | First-order high-probability envelopes (Proposition 6), zero persistence probability (Lemma 7), Theorem 1, specialization to `renewalCoveringMeasure`, and a.s. generator counting inversion. |

## Key Formalized Results

All declarations live in `namespace Papers.arxiv_2405_05793`.

| Paper Item / Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Equations (1)–(3) (`main.tex:88–118`) | `IsRenewalCoveringProcess`, `lam`, `renewalCoveringMeasure`, `isRenewalCoveringProcess_renewalCoveringMeasure`, `canonicalRenewalCoveringMeasure`, `isRenewalCoveringProcess_canonicalRenewalCoveringMeasure`, `sieveWaitingTime_hasLaw_shiftedGeometricMeasure` | `Defs`, `Model`, `Conditioning` |
| Theorem 1 (`main.tex:121–126, 655–700`) | `tendsto_P_div_mul_log_ae`, `tendsto_P_div_mul_log_renewalCoveringMeasure_ae` | `MainTheorem` |
| Generator counting inversion (`main.tex:138`) | `tendsto_card_le_div_div_log_one`, `tendsto_card_P_le_div_div_log_ae`, `tendsto_card_P_le_div_div_log_renewalCoveringMeasure_ae` | `OnionBounds`, `MainTheorem` |
| Conjecture 1 (`main.tex:144–149`) | `SecondOrderFluctuationConverges`, `secondOrderFluctuationConjecture`, `SecondOrderFluctuationConjectureStatement` | `Defs` |
| Lemma 1 (`main.tex:182–186`) | `prob_lam_le_and_sum_gaps_ge_le`, `isStochasticallyDominated_ind_sum_gaps` | `Domination` |
| Lemma 2 (`main.tex:220–225`) | `prob_lam_ge_and_sum_gaps_ge_le`, `isStochasticallyDominated_ind_forall_ge_sum_gaps` | `Domination` |
| Proposition 1 (`main.tex:228–232`) | `shiftedGeo_sum_chernoff_two_sided`, `shiftedGeo_sum_chernoff_eventually`, `shiftedGeo_sum_eventually_abs_sub_le_ae`, `shiftedGeo_chernoff_literal_counterexample`, `not_exists_shiftedGeo_sum_chernoff_without_prefactor` | `ShiftedGeometric` |
| Lemma 3 (`main.tex:238–263`) | `prob_forall_le_lam_eq_zero`, `tendsto_lamReal_zero_ae` | `Domination` |
| Lemma 4 (`main.tex:265–290`) | `eventually_linear_lt_P_ae`, `prob_eventually_linear_lt_P_eq_one`, `probReal_eventually_linear_lt_P_eq_one` | `Domination` |
| Lemma 5 (`main.tex:301–344`) | `isSlowlyVaryingSeq_lamReal_ae`, `tightness_lamCeil_ratio` | `Tightness` |
| Corollary 1 (`main.tex:347–353`) | `isSlowlyVaryingSeq_inv_lamReal_ae`, `isSlowlyVaryingSeq_inv_sq_lamReal_ae`, `tightness_inv_lamCeil_ratio`, `tightness_inv_sq_lamCeil_ratio` | `Tightness` |
| Proposition 2 (`main.tex:360–392`) | `tendsto_rpow_neg_mul_seqCeil_zero`, `tendsto_sum_Icc_div_mul_seqCeil_one`, `tendsto_sum_Icc_floor_div_mul_seqCeil_one` | `SlowlyVaryingSequences` |
| Proposition 3 (`main.tex:400–434`) | `tightness_karamata_inv_lamCeil`, `tightness_karamata_inv_lamReal_nat`, `tightness_rpow_neg_inv_lamCeil`, `tightness_rpow_neg_inv_lamReal_nat` | `Tightness` |
| Corollary 2 (`main.tex:437–445`) | `tightness_karamata_inv_sq_lamCeil`, `tightness_karamata_inv_sq_lamReal_nat`, `tightness_rpow_neg_inv_sq_lamCeil`, `tightness_rpow_neg_inv_sq_lamReal_nat` | `Tightness` |
| Lemma 6 (`main.tex:452–502`) | `quenched_chebyshev_tendsto_zero`, `varStoppedGapSum`, `integral_varStoppedGapSum_sq_le`, `tendsto_probReal_abs_P_sub_sum_inv_lamReal_gt_zero` | `QuenchedConcentration`, `Concentration` |
| Proposition 4 (`main.tex:506–558`) | `quenched_mcdiarmid_concentration`, `quenched_mcdiarmid_concentration_compl`, `quenched_mcdiarmid_concentration_literal` | `QuenchedConcentration` |
| Proposition 5 & Equation (5) (`main.tex:164–166, 565–582`) | `annealed_concentration_P_sub_sum_inv_lamReal_lt`, `annealed_concentration_P_sub_sum_inv_lamReal` | `TailConcentration` |
| Proposition 6 (`main.tex:588–598`) | `probReal_forall_P_mem_Icc_mul_div_lamReal`, `probReal_forall_P_le_rpow_one_add`, `concentration_P_first_order` | `MainTheorem` |
| Lemma 7 (`main.tex:612–642`) | `not_forall_gt_one_add_mul_log_of_concentration`, `not_forall_lt_one_sub_mul_log_of_concentration`, `prob_forall_gt_one_add_mul_log_eq_zero`, `prob_forall_lt_one_sub_mul_log_eq_zero` | `OnionBounds`, `MainTheorem` |
| Logarithmic power crossing (`main.tex:644–646`) | `mul_log_rpow_le_mul_log_of_exp_lt`, `mul_log_le_mul_log_rpow_of_lt_exp`, `mul_log_rpow_le_mul_log_nat_of_exp_lt`, `mul_log_le_mul_log_rpow_nat_of_lt_exp` | `SlowlyVaryingSequences` |
