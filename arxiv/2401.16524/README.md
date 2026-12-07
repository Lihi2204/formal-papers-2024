# Central Limit Theorem on Symmetric Kullback–Leibler (KL) Divergence (`arXiv:2401.16524v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helder Rojas and Artem Logachov, *"Central Limit Theorem on Symmetric Kullback–Leibler (KL) Divergence"* (`arXiv:2401.16524v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `LLH_v1.tex` (`arXiv:2401.16524v1`).

### 1. Asymptotic Variance Normalization in Theorem 2 and Lemma 3

- **Source statement (`LLH_v1.tex:317-326`, `706-714`)**: Theorem 2 and Lemma 3 write the limiting variance $\sigma^2$ as
  $$\mathbf{E}\Biggl(\sum_{j=1}^r \Biggl(\Bigl(\frac{1}{p}\sum_{i=1}^n(\mathbf{I}(X_i=a_j,Y_i=1)-pp_j) - p_j\sum_{i=1}^n(\mathbf{I}(Y_i=1)-p)\Bigr)b_j + \Bigl(\frac{1}{q}\sum_{i=1}^n(\mathbf{I}(X_i=a_j,Y_i=0)-qq_j) - q_j\sum_{i=1}^n(\mathbf{I}(Y_i=0)-q)\Bigr)c_j\Biggr)\Biggr)^2,$$
  which omits the factors $1/p$ and $1/q$ in front of the group-centering terms $-p_j(\mathbf{I}(Y_i=1)-p)$ and $-q_j(\mathbf{I}(Y_i=0)-q)$ (as required by the linear-term cancellation $-\sqrt{n} p_j z_n - y_{j,n} = 0$ with $z_n = \frac{1}{np}\sum_{i=1}^n(\mathbf{I}(Y_i=1)-p)$ in `LLH_v1.tex:742-749`, whereas the displays in `LLH_v1.tex:720` and `LLH_v1.tex:840` carry the same omitted $1/p$ and $1/q$ factors) and retains an unnormalized sum $\sum_{i=1}^n$ inside the expectation (which scales linearly with $n$).
- **Formalized statement**: `Papers.arxiv_2401_16524.linAsympVar` and `Papers.arxiv_2401_16524.klAsympVar` define $\sigma^2 = \mathbf{E}[W_0^2]$ using the properly normalized single-observation influence score
  $$W_0 = \sum_{a}\Biggl(\frac{1}{p}\bigl((\mathbf{1}_{\{X_0=a,Y_0=1\}}-pp_a) - p_a(\mathbf{1}_{\{Y_0=1\}}-p)\bigr)b_a + \frac{1}{q}\bigl((\mathbf{1}_{\{X_0=a,Y_0=0\}}-qq_a) - q_a(\mathbf{1}_{\{Y_0=0\}}-q)\bigr)c_a\Biggr).$$
- **Counterexample (`Papers/arxiv_2401_16524/Errata.lean`)**: For $\alpha = \mathrm{Fin}\ 2$, $p = 1/3$, $\mathbf{p} = (1/4, 3/4)$, $\mathbf{q} = (3/4, 1/4)$, and $n = 1$, all standing assumptions hold, yet `errata_asympVar_lt` proves that the literal variance formula strictly exceeds the true asymptotic variance by $\frac{1}{8}(\ln 3)^2 > 0$.

### 2. Indicator Event and Extremal-Coordinate Definitions in Lemma 1

- **Source statement (`LLH_v1.tex:508-511`, `524-525`)**:
  1. Equation (`\ref{26.11.7}`) in Lemma 1 prints the group-`1` event $\mathbf{I}(X_i = a_j, Y_i = 1) - q q_j$ inside the tail bound for group `0`, whereas the mean of $\mathbf{I}(X_i = a_j, Y_i = 0)$ is $q q_j$.
  2. At the end of Lemma 1 (`LLH_v1.tex:524-525`), $p_{\max}$, $q_{\min}$, and $q_{\max}$ are all printed as $\min_{1\le j\le r} p_j$, whereas the proof uses $\max_{1\le j\le r} p_j$ (`LLH_v1.tex:579`) and the minimum and maximum of $q_j$ (`LLH_v1.tex:601-622`).
- **Formalized statement**: `Papers.arxiv_2401_16524.measureReal_empJointZero_sub_gt` and `Papers.arxiv_2401_16524.measureReal_abs_empJointZero_sub_gt` use the group-`0` indicator $\mathbf{I}(X_i = a_j, Y_i = 0)$, and `probMin` / `probMax` formalize the infimum and supremum over coordinates.
- **Counterexample (`Papers/arxiv_2401_16524/Errata.lean`)**: For $\alpha = \mathrm{Fin}\ 2$, $p = 3/4$, $\mathbf{p} = (3/4, 1/4)$, $\mathbf{q} = (1/4, 3/4)$, $g = 1/16$, $a = 0$, and $n = 1600$, `errata_lemmaOne_tail_gt_bound` proves that the literal probability for $\mathbf{I}(X_i = a_j, Y_i = 1) - q q_j$ strictly exceeds the right-hand bound of (`\ref{26.11.7}`).

## Source & Attribution

- **Title**: *Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence*
- **Author(s)**: Helder Rojas, Artem Logachov
- **Copyright**: Copyright © 2024 Helder Rojas, Artem Logachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16524 (`arXiv:2401.16524v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, auxiliary concentration inequalities, influence-function linearizations, and asymptotic limit theorems in `arXiv:2401.16524v1` (`LLH_v1.tex`) under standard Lean axioms:

- **Discrete & measure-theoretic symmetric KL divergence (`Papers.arxiv_2401_16524.Basic`)**: defines finite-alphabet Kullback–Leibler divergence (`klDivVec`) and symmetric Kullback–Leibler (Jeffreys) divergence (`symKLDivVec`), establishes Gibbs' inequality, symmetry, nonnegativity, and identity of indiscernibles, bridges them to `InformationTheory.klDiv` and `InformationTheory.jeffreysDiv` on finite measurable spaces, and defines the population conditional laws (`condProbOne`, `condProbZero`), extremal parameters (`probMin`, `probMax`), empirical estimators (`empProbOne`, `empProbZero`, `symKLEstimator`), and estimation error (`symKLError`).
- **Hoeffding concentration & canonical two-group product model (`Papers.arxiv_2401_16524.TwoGroupModel`)**: proves symmetric-interval Hoeffding tail bounds on `Finset.range n` and constructs the canonical infinite i.i.d. product probability space `twoGroupMeasure` on `ℕ → α × Fin 2` via `MeasureTheory.Measure.infinitePi`.
- **Finite-sample exponential concentration bounds (`Papers.arxiv_2401_16524.Concentration`)**: formalizes Lemma 1 (, equations `25.11.1`, `25.11.2`, `26.11.5`, `26.11.7`, `25.11.3`, `25.11.5`), Lemma 2 (, equation `25.11.18`), and their quarter-power sub-exponential decay corollaries at rate $\exp(-C\sqrt{n})$.
- **Influence linearization & asymptotic normality of linear combinations (`Papers.arxiv_2401_16524.Linearization`)**: formalizes the influence-function approximations (`26.11.8`–`26.11.19`) and proves Lemma 3 (, `lemma_three_clt`) via the Lindeberg–Lévy central limit theorem and Slutsky's perturbation theorem.
- **Main asymptotic theorems (`Papers.arxiv_2401_16524.MainTheorems`)**: proves Theorem 1 (, Strong Law of Large Numbers, `theorem_one_lln`) and Theorem 2 (, Central Limit Theorem, `theorem_two_clt`) via the Taylor-remainder and ratio-perturbation estimates (`27.11.11`–`27.11.8`), together with specializations to `twoGroupMeasure` and a non-degenerate `Fin 2` witness (`exists_nondegenerate_twoGroup_clt`) with strictly positive limiting variance.
- **Formalization notes & counterexamples (`Papers.arxiv_2401_16524.Errata`)**: documents two minor formula discrepancies in `arXiv:2401.16524v1` (see `## Formalization Notes`) with explicit `Fin 2` counterexamples (`errata_asympVar_lt`, `errata_lemmaOne_tail_gt_bound`).
