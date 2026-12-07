# Formalization of `arXiv:2404.07028`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Approximations of expectations under infinite product measures*
**Authors**: Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, and Eilon Solan
**Source**: `main.tex`
**Umbrella module**: `Papers/arxiv-2404.07028.lean` (`Papers.«arxiv-2404.07028»`)

## Formalization Notes

Source: Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, and Eilon Solan,
*Approximations of expectations under infinite product measures*, `arXiv:2404.07028`
(`main.tex`).

### 1. Inverted Inclusion Typo $W_\varepsilon(\sigma, f) \subseteq S_\varepsilon(\sigma, f)$

1. **Exact source location**:
   `main.tex`, Section 2, line 146:
   > Let $W_{\epsilon}(\sigma,f) \subseteq X$ and $S_{\epsilon}(\sigma,f) \subseteq X$ denote the
   > sets of weak and respectively strong $\epsilon$-approximations of the expectation of $f$ under
   > $\sigma$. Thus, $W_{\epsilon}(\sigma,f) \subseteq S_{\epsilon}(\sigma,f)$.

   Notice that three lines earlier (`main.tex`, line 143), the authors state the correct direction:
   > Obviously, if $x \in X$ is a strong $\epsilon$-approximation of the expectation of $f$ under
   > $\sigma$, then $x$ is also a weak $\epsilon$-approximation.

2. **Mathematical counterexample**:
   Take Polish Borel spaces $X_i = \{0, 1\}$ (`Bool`) for each $i \in \mathbb{N}$, let
   $\sigma = \bigotimes_{i \in \mathbb{N}} \sigma_i$ be the fair-coin product probability measure
   with $\sigma_i(\{0\}) = \sigma_i(\{1\}) = 1/2$ (`Papers.«arxiv_2404_07028».boolFairCoins`), and define
   the bounded Borel-measurable function $f : \prod_{i \in \mathbb{N}} \{0, 1\} \to \mathbb{R}$
   (`Papers.«arxiv_2404_07028».boolApproxTestFn`) by
   $$f(x) = \begin{cases}
     2 & \text{if } x_i = 1 \text{ for all sufficiently large } i,\\
     0 & \text{if } x_i = 0 \text{ for all sufficiently large } i,\\
     \tfrac{1}{2} & \text{otherwise.}
   \end{cases}$$
   Since the eventually-constant events are countable, $\mathbb{E}_\sigma[f] = 1/2$.
   Alternatively, even on Example 7 (`main.tex:234–237`), Theorem 4 gives
   $\sigma(W_0(\sigma, f)) = 1$ (so $W_0(\sigma, f) \neq \emptyset$) while $S_0(\sigma, f) = \emptyset$.
   On the explicit witness above at $\varepsilon = 1/4 > 0$, the constant sequence
   $x^{(0)} = (0, 0, \ldots)$ satisfies $x^{(0)} \in W_{1/4}(\sigma, f)$ (for instance by splicing
   weights $1/4$ on $\delta_1$ and $3/4$ on $\delta_0$, or via the single-coordinate / finite-prefix
   witness in `Papers.«arxiv_2404_07028».mem_weakApproxSet_boolApproxTestFn_false`), whereas for every
   prefix length $n \in \mathbb{N}$, splicing $\sigma_0 \otimes \cdots \otimes \sigma_{n-1}$ with
   tail Dirac masses at $0$ concentrates entirely on sequences that are eventually $0$, giving
   expectation $0$ and error $|0 - 1/2| = 1/2 > 1/4$, so $x^{(0)} \notin S_{1/4}(\sigma, f)$.

3. **Lean 4 counterexample and formalization**:
   `Papers.«arxiv_2404_07028».not_forall_weakApproxSet_subset_strongApproxSet` in
   `Papers/arxiv-2404.07028/WeakApprox.lean` refutes the universal inclusion
   `weakApproxSet ε σ f ⊆ strongApproxSet ε σ f` while satisfying all ambient hypotheses of
   Section 2 (countable product of Polish Borel spaces, $\varepsilon = 1/4 \ge 0$, product
   probability measure `boolFairCoins`, and bounded Borel-measurable `boolApproxTestFn`). In
   addition, `Papers.«arxiv_2404_07028».exists_polish_strict_strongApproxSet_ssubset_weakApproxSet` in
   `Papers/arxiv-2404.07028/Defs.lean` exhibits the strict chain
   $\emptyset \subsetneq S_\varepsilon(\sigma, f) \subsetneq W_\varepsilon(\sigma, f) \subsetneq X$.

4. **Sharp amended theorem**:
   `Papers.«arxiv_2404_07028».IsStrongEpsApprox.isWeakEpsApprox` and
   `Papers.«arxiv_2404_07028».strongApproxSet_subset_weakApproxSet` in `Papers/arxiv-2404.07028/Defs.lean`
   prove the true inclusion $S_\varepsilon(\sigma, f) \subseteq W_\varepsilon(\sigma, f)$ matching
   `main.tex:143` over arbitrary coordinate measurable spaces without additional hypotheses.

### 2. Editorial Indexing Note (Not a Theorem Statement Error)

- In the proof of Lemma 3 (`main.tex`, lines 153–154), the authors
  write $\Sigma^n := \prod_{i=1}^n \Sigma_i$ and splice $(\tau_1, \ldots, \tau_n)$ with
  $(x_{n+1}, x_{n+2}, \ldots)$, shifting the cutoff index by $1$ relative to Definition 1
  (`main.tex:128–131`, which uses $i < n$ and $(x_n, x_{n+1}, \ldots)$ for $n \in \{1, 2, \ldots\}$;
  at $n = 1$, Definition 1 includes the $0$-coordinate pure Dirac case, which corresponds to $n = 0$
  in Lemma 3's phrasing). Under Lean's canonical $0$-based indexing `ℕ = {0, 1, 2, ...}`,
  `Papers.«arxiv_2404_07028».prefixDiracMeasure n τ x` splices `τ : ∀ i : Fin n, Measure (X i)` on
  coordinates `i < n` with `Measure.dirac (x i)` on `i ≥ n`, uniformly covering both $n = 0$ (pure
  Dirac) and $n \ge 1$ and proving Lemma 3 (`Papers.«arxiv_2404_07028».analyticSet_weakApproxSet`) with zero
  index gap.

## Source & Attribution

- **Title**: *Approximations of expectations under infinite product measures*
- **Author(s)**: Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, Eilon Solan
- **Copyright**: Copyright © 2024 Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, Eilon Solan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07028 (`arXiv:2404.07028v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- **Prerequisites**: All descriptive set-theoretic, measure-theoretic, and martingale prerequisites
  (analytic and co-analytic sets on Polish spaces, Lusin's universal measurability theorem, unique
  measure extension to the universal $\sigma$-algebra, product kernels under weak convergence of
  Borel probability measures, Lévy's downward martingale convergence theorem, and the
  universal-measurability Kolmogorov zero-one law) are proved under standard Lean axioms across
  `Mathlib`, `TauCeti`, `PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable`, and
  `Papers/arxiv-2404.07028/`.
- **Section 5 open question**: Section 5 (`main.tex:302–305`) poses an open question for $d \ge 2$
  vector-valued weak $0$-approximations while noting that the affirmative answer holds when $d = 1$
  and when $f : X \to \mathbb{R}^d$ is tail-measurable; both proved cases are formalized
  (`Papers.«arxiv_2404_07028».exists_prefixDiracMeasure_integral_eq_euclideanSpace_one` and
  `Papers.«arxiv_2404_07028».exists_eq_integral_of_measurable_tailProcess_euclideanSpace`).

## Layer 3 Infrastructure Added (`PaperLib`)

- `PaperLib/MeasureTheory/MeasurableSpace/UniversallyMeasurable.lean`
  (documented in `PaperLib/MeasureTheory/MeasurableSpace`):
  - `MeasureTheory.UniversallyMeasurableSet` and `MeasurableSpace.universallyMeasurable`
    ($\mathcal{M}^{\mathrm{u}}$), $\sigma$-algebra closure laws, discrete collapse, and idempotence
    $(\mathcal{M}^{\mathrm{u}})^{\mathrm{u}} = \mathcal{M}^{\mathrm{u}}$.
  - Unconditional 5-way equivalence `MeasureTheory.universallyMeasurableSet_tfae` across
    probability, finite, $\sigma$-finite, and $s$-finite measures, plus contravariant measurable
    pullback functoriality.
  - Lusin's universal measurability theorem for analytic ($\boldsymbol{\Sigma}^1_1$), co-analytic
    ($\boldsymbol{\Pi}^1_1$), and $\sigma(\boldsymbol{\Sigma}^1_1)$-measurable subsets of Hausdorff
    spaces with `[OpensMeasurableSpace X]`.
  - Unique measure extension `MeasureTheory.Measure.toUniversallyMeasurable` and
    `MeasureTheory.existsUnique_measure_universallyMeasurable_extending` for $s$-finite measures,
    preserving finiteness and probability mass.
  - Explicit real-line separation witnesses $\mathcal{B}(\mathbb{R}) <
    \mathcal{B}(\mathbb{R})^{\mathrm{u}} < \top$.

## Module Map & Source Correspondence (`Papers/arxiv-2404.07028/`)

| Module | Source section / item | Key Lean declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2: $\Sigma$, Def. 1, Def. 2, $S_\varepsilon \subseteq W_\varepsilon$, Lemma 3, universal/null measurability | `Papers.«arxiv_2404_07028».productProbMeasures`, `Papers.«arxiv_2404_07028».prefixDiracMeasure`, `Papers.«arxiv_2404_07028».strongPrefixMeasure`, `Papers.«arxiv_2404_07028».singleCoordMeasure`, `Papers.«arxiv_2404_07028».weakApproxSet`, `Papers.«arxiv_2404_07028».strongApproxSet`, `Papers.«arxiv_2404_07028».strongApproxSet_subset_weakApproxSet`, `Papers.«arxiv_2404_07028».analyticSet_weakApproxSet`, `Papers.«arxiv_2404_07028».measurableSet_strongApproxSet`, `Papers.«arxiv_2404_07028».universallyMeasurableSet_weakApproxSet`, `Papers.«arxiv_2404_07028».exists_polish_strict_strongApproxSet_ssubset_weakApproxSet` |
| `ZeroOneLaw.lean` | Intro line 79, Sec. 5 tail case (`main.tex:304`), Appendix Lemma 10 | `Papers.«arxiv_2404_07028».TailEquiv`, `Papers.«arxiv_2404_07028».IsTailSet`, `Papers.«arxiv_2404_07028».infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet`, `Papers.«arxiv_2404_07028».toUniversallyMeasurable_infinitePi_eq_zero_or_one_of_isTailSet`, `Papers.«arxiv_2404_07028».ae_eq_integral_of_measurable_tailProcess_real`, `Papers.«arxiv_2404_07028».exists_eq_integral_of_measurable_tailProcess_real`, `Papers.«arxiv_2404_07028».exists_eq_integral_of_measurable_tailProcess_euclideanSpace`, `Papers.«arxiv_2404_07028».exists_non_tail_not_exists_eq_integral` |
| `WeakApprox.lean` | Sec. 3 Theorem 4, Claims 0–2, Remark 5 (`main.tex:218`), Sec. 5 $d = 1$ (`main.tex:304`), Formalization note (`main.tex:146`) | `Papers.«arxiv_2404_07028».tailValueHull`, `Papers.«arxiv_2404_07028».tailHullLowerSet`, `Papers.«arxiv_2404_07028».tailHullMemSet`, `Papers.«arxiv_2404_07028».tailHullUpperSet`, `Papers.«arxiv_2404_07028».isCoanalyticSet_tailHullLowerSet`, `Papers.«arxiv_2404_07028».isCoanalyticSet_tailHullUpperSet`, `Papers.«arxiv_2404_07028».analyticSet_tailHullMemSet`, `Papers.«arxiv_2404_07028».tailHullMemSet_subset_weakApproxSet_zero`, `Papers.«arxiv_2404_07028».infinitePi_tailHullMemSet_eq_one`, `Papers.«arxiv_2404_07028».infinitePi_weakApproxSet_zero_eq_one`, `Papers.«arxiv_2404_07028».toUniversallyMeasurable_infinitePi_weakApproxSet_zero_eq_one`, `Papers.«arxiv_2404_07028».exists_singleCoordMeasure_integral_eq`, `Papers.«arxiv_2404_07028».exists_prefixDiracMeasure_integral_eq_euclideanSpace_one`, `Papers.«arxiv_2404_07028».not_forall_weakApproxSet_subset_strongApproxSet`, `Papers.«arxiv_2404_07028».exists_uncountable_polish_weakApproxSet_zero_eq_one` |
| `StrongApprox.lean` | Sec. 3 Theorem 6, Example 7 | `Papers.«arxiv_2404_07028».condExp_tailFamily_ae_eq_integral_strongPrefixMeasure`, `Papers.«arxiv_2404_07028».condExp_condExp_tailFamily_succ`, `Papers.«arxiv_2404_07028».ae_tendsto_integral_strongPrefixMeasure`, `Papers.«arxiv_2404_07028».infinitePi_strongApproxSet_eq_one`, `Papers.«arxiv_2404_07028».toUniversallyMeasurable_infinitePi_strongApproxSet_eq_one`, `Papers.«arxiv_2404_07028».strongApproxSet_zero_allTrueIndicator_eq_empty`, `Papers.«arxiv_2404_07028».strongApproxSet_zero_dyadicBernoulliMeasure_eq_empty`, `Papers.«arxiv_2404_07028».exists_uncountable_polish_strongApproxSet_eq_one` |
| `Applications.lean` | Sec. 4: $\Sigma^*$, Theorem 8, Example 9 (`main.tex:286–290`), Decision Theory (`main.tex:292–297`) | `Papers.«arxiv_2404_07028».IsPureMeasure`, `Papers.«arxiv_2404_07028».IsEventuallyPureFamily`, `Papers.«arxiv_2404_07028».eventuallyPureProbMeasures`, `Papers.«arxiv_2404_07028».minmaxValue`, `Papers.«arxiv_2404_07028».finitisticMinmaxValue`, `Papers.«arxiv_2404_07028».minmaxValue_le_finitisticMinmaxValue`, `Papers.«arxiv_2404_07028».minmaxValue_eq_finitisticMinmaxValue`, `Papers.«arxiv_2404_07028».minmaxValue_lt_finitisticMinmaxValue_infiniteActionPayoff`, `Papers.«arxiv_2404_07028».markovPayoffSet`, `Papers.«arxiv_2404_07028».eventuallyPureMarkovPayoffSet`, `Papers.«arxiv_2404_07028».eventuallyPureMarkovPayoffSet_eq_markovPayoffSet`, `Papers.«arxiv_2404_07028».exists_uncountable_polish_game_minmaxValue_eq`, `Papers.«arxiv_2404_07028».exists_uncountable_polish_markovPayoffSet_eq` |

## Indexing Convention

- **Coordinate indexing**: The paper writes $\mathbb{N} = \{1, 2, \ldots\}$ so $\{i \in \mathbb{N} : i < n\}$ has size $n - 1$ ($n = 1$ giving pure Dirac $\delta_x$). In Lean we index by `ℕ = {0, 1, 2, ...}` so `{i : ℕ | i < n}` (`Fin n`) has size $n$ ($n = 0$ giving `Measure.dirac x`), corresponding under the canonical order bijection `(· + 1) : ℕ ≃o ℕ+`.
- **Formalization notes**: Documented in `## Formalization Notes` (notably the inverted inclusion typo $W_\varepsilon(\sigma, f) \subseteq S_\varepsilon(\sigma, f)$ at `main.tex:146`, refuted by `Papers.«arxiv_2404_07028».not_forall_weakApproxSet_subset_strongApproxSet` and repaired as `Papers.«arxiv_2404_07028».strongApproxSet_subset_weakApproxSet` matching `main.tex:143`).
