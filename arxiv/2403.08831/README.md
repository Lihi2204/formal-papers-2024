# Majority-of-Three: The Simplest Optimal Learner? (`arXiv:2403.08831v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Majority-of-Three: The Simplest Optimal Learner?* (`arXiv:2403.08831v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or unproved external pillars.

## Formalization Notes

The notes below record statement-level refinements encountered while formalizing *Majority-of-Three:
The Simplest Optimal Learner?* (`arXiv:2403.08831v1`) in Lean 4 under standard Lean axioms, along
with the corresponding Lean 4 theorems and counterexamples in `Papers/arxiv_2403_08831/`.

---

### 1. Truncated vs. Untruncated Logarithm in Theorem 1.2

- **Source location (`arXiv:2403.08831v1`)**: Theorem 1.2 (`intro.tex:63-71`, restated at
  `highprobbound5.tex:3`), compared with Lemma 4.1
  (`highprobbound5.tex:6-15`) and the proof of Theorem 1.2
  (`highprobbound5.tex:17-27`).
- **Note**: In `intro.tex:127`, $\log(x)$ denotes the base-$2$ logarithm $\log_2(x)$ while
  $\mathrm{Log}(x) = \max\{2, \log(x)\}$ denotes the truncated base-$2$ logarithm. Lemma 4.1
  (`highprobbound5.tex:12`) and the proof of Theorem 1.2 (`highprobbound5.tex:24`) state and prove
  the high-probability upper bound in terms of $\mathrm{Log}$, whereas the theorem statement at
  `intro.tex:69` and `highprobbound5.tex:3` writes untruncated $\log$:
  $$\Pr_{X \sim P}\!\left[\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2}, \widehat{f}_{S_3})(X)
    \ne f^\star(X)\right] \le C \left(\frac{d}{n}\log\!\left(\log\!\left(
    \min\!\left\{\frac{n}{d}, \frac{1}{\delta}\right\}\right)\right) +
    \frac{1}{n}\log\!\left(\frac{1}{\delta}\right)\right).$$
  When $\min\{n/d, 1/\delta\} = 2$ (for instance at $n = 2d$ and $\delta = 1/2$, which satisfy
  $n \ge 1$, $d \ge 1$, and $\delta \in (0, 1/2]$), $\log_2(\log_2(2)) = \log_2(1) = 0$ and
  $\log_2(1/\delta) = 1$, so the untruncated right-hand side equals $C / (2d) \to 0$ as
  $d \to \infty$, whereas Majority-of-Three on $n = 2d$ draws can still incur constant PAC error
  with probability exceeding $1 - \delta = 1/2$.
- **Counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_2403_08831.exists_erm_majOfThree_pacError_ge_at_two_mul_vcDim`: for every
    $d \ge 1$, on `Fin (28 * d)` equipped with the uniform probability distribution, the
    bounded-support class $\{f: \mathrm{Fin}(28d) \to \mathrm{Bool} \mid |\{x: f(x) =
    \mathrm{true}\}| \le d\}$ has exact VC dimension $d$, contains $f^\star \equiv \mathrm{false}$,
    and admits a jointly measurable ERM $\widehat{f}$ whose Majority-of-Three error at $n = 2d$ is
    at least $1/56$ with probability at least $4/7 > 1/2$.
  - `Papers.arxiv_2403_08831.exists_counterexample_majOfThree_untruncated_logb` and
    `Papers.arxiv_2403_08831.not_exists_const_majOfThree_untruncated_logb`: refutes the literal
    untruncated `Real.logb 2` bound in every universe $u$ for every real constant $C$.
- **Formalized statements (`HighProbBound.lean`)**:
  - `Papers.arxiv_2403_08831.majOfThree_high_prob_truncLog` and
    `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_truncLog`: prove the unconditional
    `ProbabilityTheory.truncLog` bound matching `highprobbound5.tex:24` for all $d \in \mathbb{N}$,
    $n \ge 1$, and $\delta \in (0, 1/2]$ with $C = 6600000$.
  - `Papers.arxiv_2403_08831.majOfThree_high_prob_logb` and
    `Papers.arxiv_2403_08831.exists_const_majOfThree_high_prob_logb`: prove the literal
    `Real.logb 2` formula under $1 \le d$ and $16 \le \min\{n/d, 1/\delta\}$, where
    $\mathrm{Log}(\mathrm{Log}(\min\{n/d, 1/\delta\})) = \log_2(\log_2(\min\{n/d, 1/\delta\}))$ and
    $\mathrm{Log}(1/\delta) = \log_2(1/\delta)$.

---

### 2. Regime $1 \le d \le 2n$ and Version-Space Separability in Lemma A.1

- **Source location (`arXiv:2403.08831v1`)**: Lemma A.1 (`appendixA3.tex:7-19`,
  `\label{lem:uniform}` and `\label{uniformconvergenceweakbound}`), citing Blumer, Ehrenfeucht,
  Haussler, and Warmuth (*J. ACM* 36(4), 1989) and Haussler, Littlestone, and Warmuth (*Inform.
  and Comput.* 115(2), 1994).
- **Note**:
  1. *Sample-size regime for the untruncated logarithm*: Equation `\label{lem:uniform}` states
     $$\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) \le \frac{2}{n}\left(
       d \log\!\left(\frac{2 e n}{d}\right) + \log\!\left(\frac{2}{\delta}\right)\right)$$
     without restricting $d$ relative to $n$. Because Sauer–Shelah bounds the growth function by
     $(e \cdot 2n / d)^d$ only for $1 \le d \le 2n$, when $d$ is large relative to $n$ the negative
     term $d \log_2(2 e n / d)$ can make the right-hand side strictly negative. By contrast, the
     truncated-logarithm bound `\label{uniformconvergenceweakbound}` (`appendixA3.tex:18`) used
     throughout the rest of the paper holds for all $d \in \mathbb{N}$ and $n \ge 1$.
  2. *Measurability/separability of the uncountable version-space supremum*: As noted in
     Blumer et al. (1989, Appendix A1, Definition A1.1, "well-behaved" hypothesis spaces), bounding
     the uncountable supremum $\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f)$ over an arbitrary
     function class requires a separability/countability hypothesis in addition to individual Borel
     measurability of $f \in \mathcal{F}$; for a single jointly measurable ERM learner
     (`IsERM ℱ f_hat`), no countability hypothesis on $\mathcal{F}$ is needed.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_2403_08831.exists_fin_counterexample_blumer_without_vcDim_le_two_mul` and
    `Papers.arxiv_2403_08831.not_uniform_convergence_blumer_without_vcDim_le_two_mul`: at
    $d = 10$, $n = 1$, $\delta = 1/2$ on `Fin 12` under the uniform distribution, the
    bounded-support class has exact VC dimension $10$, every sample $S: \mathrm{Fin}\,1 \to
    \mathrm{Fin}\,12$ admits a consistent hypothesis of PAC error $5/6$, and
    $2 (10 \log_2(2 e / 10) + \log_2 4) < 0$, so the event has probability $0 < 1 - \delta$.
  - `Papers.arxiv_2403_08831.exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis` and
    `Papers.arxiv_2403_08831.not_uniform_convergence_uncountable_of_continuumHypothesis`: under
    `Cardinal.ContinuumHypothesis`, ordering $[0, 1]$ by a well-order of order type $\omega_1$
    whose initial segments are countable yields a Borel-measurable class $\mathcal{F}$ of exact VC
    dimension $1$ containing $f^\star \equiv \mathrm{false}$ such that
    $\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) = 1$ for every sample $S \in [0, 1]^n$ under
    Lebesgue measure, violating both the `Real.logb 2` and `truncLog` version-space supremum bounds
    at $d = 1$, $n = 64$, $\delta = 1/2$.
- **Formalized statements (`Defs.lean` and `PaperLib.Probability.EmpiricalProcess.RealizableVC`)**:
  - `Papers.arxiv_2403_08831.IsERM.measureReal_pacError_le_truncLog`: holds for any jointly
    measurable ERM on arbitrary `(X, P)` and arbitrary `ℱ` (no countability, all $d \in \mathbb{N}$,
    $n \ge 1$).
  - `Papers.arxiv_2403_08831.IsERM.measureReal_pacError_le_blumer`: holds for any jointly
    measurable ERM on arbitrary `(X, P)` and arbitrary `ℱ` under `1 ≤ d` and `d ≤ 2 * n`.
  - `Papers.arxiv_2403_08831.uniform_convergence_consistentSubclass_truncLog` and
    `Papers.arxiv_2403_08831.uniform_convergence_consistentSubclass_blumer`: prove the
    version-space supremum bounds for countable measurable classes `ℱ` (for all $d \in \mathbb{N}$
    with `truncLog`, and under `1 ≤ d ≤ 2 * n` with `Real.logb 2`).

## Source & Attribution

- **Title**: *Majority-of-Three: The Simplest Optimal Learner?*
- **Author(s)**: Ishaq Aden-Ali, Mikael Møller Høgsgaard, Kasper Green Larsen, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2024 Ishaq Aden-Ali, Mikael Møller Høgsgaard, Kasper Green Larsen, Nikita Zhivotovskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08831 (`arXiv:2403.08831v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All theorems, propositions, and lemmas of `arXiv:2403.08831v1` are formalized under standard Lean
axioms in `namespace Papers.arxiv_2403_08831` over universe-polymorphic measurable instance spaces
`(X : Type u)` (`[MeasurableSpace X]`), using canonical probability and empirical-process carriers:

- **Open conjecture predicate**: Conjecture 1.3 (`intro.tex:76-84`), asking whether Majority-of-Three
  achieves the optimal $O((d + \log(1/\delta)) / n)$ high-probability PAC rate without the nested
  $\log \log$ factor, is formalized as the `Prop` definition
  `Papers.arxiv_2403_08831.MajorityOfThreeOptimalConjecture.{u}` (`MajorityDefs.lean`) and is
  nowhere assumed in any theorem.
- **Set-theoretic independence hypothesis in an auxiliary counterexample**: In `Counterexamples.lean`,
  `exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis` and
  `not_uniform_convergence_uncountable_of_continuumHypothesis` take the explicit binder
  `(hCH : Cardinal.ContinuumHypothesis)` to exhibit a Borel-measurable VC-$1$ class on $[0, 1]$
  whose uncountable version-space supremum equals $1$ on every finite sample when separability is
  omitted. No theorem of the paper depends on `ContinuumHypothesis`.
- **Measure-theoretic & sample-scaling conventions**:
  - Following $\mathcal{Z}^* = \bigcup_{i=1}^\infty \mathcal{Z}^i$ (`intro.tex:129`), sample-size
    bounds state `1 ≤ n`. A binary PAC learning algorithm (`Learner X := List (X × Bool) → X → Bool`
    in `Defs.lean`, evaluated via `learnedFun f_hat f_star S := f_hat (labelledSample f_star S)`) is
    an Empirical Risk Minimizer (`IsERM ℱ f_hat`) if on every realizable sample `S : Fin n → X` it
    outputs a sample-consistent hypothesis in `ℱ` and satisfies joint measurability
    `Measurable fun p : (Fin n → X) × X ↦ learnedFun f_hat f_star p.1 p.2` for every `f_star ∈ ℱ`,
    ensuring measurability of `pacError`, `jointPacError`, and `pointwiseErrorProb` without
    countability assumptions on `X` or `ℱ`.
  - For Simon's prefix Majority-of-Three lower bound, `intro.tex:105`
    writes $S_1, S_2, S_3 \sim P^n$ while the proof in `lowerbound.tex:80, 100` partitions a total
    sample of size $n$ into $S_1, S_2, S_3 \sim P^{n/3}$ under $6 \mid n$. Both conventions hold
    with probability at least $2/3$ and both are proved in `LowerBoundProb.lean` in explicit-witness
    and existential forms: for all `1 ≤ d ≤ n` with `ProbabilityTheory.truncLog`
    (`simon_majority_lower_bound_totalSample_truncLog`, `simon_majority_lower_bound_truncLog`) and
    in the regime `2 * d < n` where both nested `Real.logb 2` arguments are strictly positive
    (`simon_majority_lower_bound_totalSample`, `simon_majority_lower_bound`).
  - Statement refinements for untruncated base-$2$ logarithms (`Real.logb 2`) versus the paper's
    truncated logarithm $\mathrm{Log}(x) = \max\{2, \log_2 x\}$ (`ProbabilityTheory.truncLog`),
    together with compiling counterexamples, are documented in `## Formalization Notes`.

### Reusable Prerequisites in `PaperLib/`

Two general, paper-independent probability modules were added under standard Lean axioms:

- `PaperLib.Probability.Concentration.GeometricSum`: shifted geometric law
  `ProbabilityTheory.shiftedGeometricMeasure` on $\{1, 2, \dots\}$ and Svante Janson's exponential
  lower-tail concentration inequality (`ProbabilityTheory.janson_geometric_sum_lower_tail`,
  `ProbabilityTheory.pi_shiftedGeometricMeasure_real_sum_le_mul_le_exp`; *Statist. Probab. Lett.*
  135 (2018), 1–6, Theorem 3.1).
- `PaperLib.Probability.EmpiricalProcess.RealizableVC`: truncated base-$2$ logarithm
  `ProbabilityTheory.truncLog`, symmetric-difference VC invariance (`shattersSet_symmDiff_iff`,
  `hasVCDimLe_symmDiff`), double-sample permutation symmetrization, and the
  Blumer–Ehrenfeucht–Haussler–Warmuth realizable VC uniform convergence bounds (*J. ACM* 36(4)
  (1989), 929–965) in both `Real.logb 2` and `truncLog` forms.

## Module Map & Source Correspondence

| Module | Source Reference (`arXiv:2403.08831v1`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | `intro.tex:114-135`, `highprobbound5.tex:145-156`, `appendixA3.tex:7-19` | `HasVCDimFunLe`, `HasVCDimFun`, `vcDimFun`, `iidSampleMeasure`, `pacError`, `jointPacError`, `jointPacError_cond_eq_mul`, `IsERM`, `IsERM.measureReal_pacError_le_blumer`, `IsERM.measureReal_pacError_le_truncLog`, `uniform_convergence_consistentSubclass_blumer`, `uniform_convergence_consistentSubclass_truncLog` |
| `MajorityDefs.lean` | `intro.tex:46, 76-84, 89, 135-138`, `expectationbound.tex:6-16, 59-68`, `highprobbound5.tex:49-61` | `majorityVote`, `maj3`, `majOfThree`, `simonMajOfThree`, `pacError_majOfThree_le`, `pointwiseErrorProb`, `dyadicErrorRegion`, `highProbErrorRegion`, `IsERM.ae_jointPacError_eq_add_tsum_highProbErrorRegion`, `MajorityOfThreeOptimalConjecture` |
| `ConditionalERM.lean` | `expectationbound.tex:46-53`, `appendixA3.tex:20-66`; `highprobbound5.tex:115-124`, `appendixA3.tex:119-146` | `expected_pacError_cond_le`, `expected_pacError_cond_le_of_hasVCDimFun`, `conditional_uniform_convergence`, `conditional_uniform_convergence_of_hasVCDimFun` |
| `ExpectationBound.lean` | `intro.tex:49-56`, `expectationbound.tex:19-43, 57-92` | `measureReal_dyadicErrorRegion_le`, `integral_jointPacError_le` ($c = 8000$), `exists_const_integral_jointPacError_le`, `integral_pacError_majOfThree_le` ($C = 24000$), `exists_const_integral_pacError_majOfThree_le` |
| `ConditionalJoint.lean` | `highprobbound5.tex:38-46, 76-87, 126-206`, `appendixA3.tex:67-117` | `conditional_joint_mistake_high_prob`, `helpermarkov_region_mass_le`, `helpermarkov_region_one_mass_le`, `helpermarkov_simultaneous_jointPacError_le`, `exists_helpermarkov` |
| `HighProbBound.lean` | `intro.tex:63-71`, `highprobbound5.tex:3-27, 48-112` | `joint_mistake_high_prob` ($c = 1100000$), `exists_const_joint_mistake_high_prob`, `majOfThree_high_prob_truncLog` ($C = 6600000$), `exists_const_majOfThree_high_prob_truncLog`, `majOfThree_high_prob_logb`, `exists_const_majOfThree_high_prob_logb` |
| `LowerBoundClass.lean` | `lowerbound.tex:22-92`, `figurev3.tikz` | `UnitInterval01`, `uniform01`, `unionOfIocClass`, `hasVCDimFun_unionOfIocClass` (`HasVCDimFun (unionOfIocClass d) (4 * d)`), `badIntervalERM`, `isERM_badIntervalERM`, `pacError_simonMajOfThree_badIntervalERM_ge` |
| `LowerBoundProb.lean` | `intro.tex:104-110`, `lowerbound.tex:10, 80-121`, `AppendixB.tex:1-39` | `coupon_collector_hit_ge_eq_geom_sum_le`, `coupon_collector_empty_ge_geom_sum`, `prob_card_L1Set_appendSample_ge_two_thirds`, `simon_majority_lower_bound_totalSample_truncLog`, `simon_majority_lower_bound_totalSample`, `simon_majority_lower_bound_truncLog`, `simon_majority_lower_bound` |
| `Counterexamples.lean` | `intro.tex:69`, `highprobbound5.tex:3`, `appendixA3.tex:7-15` | `exists_counterexample_majOfThree_untruncated_logb`, `not_exists_const_majOfThree_untruncated_logb`, `exists_fin_counterexample_blumer_without_vcDim_le_two_mul`, `exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis` |

## Verification

Build, lint, and check the axiom footprint of the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_08831'
```
