module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.ExplorationAndDemand
public import Papers.arxiv_2408_14949.FiniteStateRates
public import Papers.arxiv_2408_14949.HolderClass
public import Papers.arxiv_2408_14949.HolderLowerBound
public import Papers.arxiv_2408_14949.HolderRates
public import Papers.arxiv_2408_14949.KLDivergence
public import Papers.arxiv_2408_14949.MetricEntropy
public import Papers.arxiv_2408_14949.Model
public import Papers.arxiv_2408_14949.TaskAllocation
public import Papers.arxiv_2408_14949.WitnessesAndErrata

/-!
# The Asymptotic Cost of Complexity (`arXiv:2408.14949v1`)

Umbrella module re-exporting the formalization of Martin W. Cripps, *"The Asymptotic Cost of
Complexity"* (`arXiv:2408.14949v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope & Summary

Formalizes the complete mathematical core of `arXiv:2408.14949v1` (`PreciseInformation.tex`,
lines 1–1546 up to `\end{document}`):

- `Papers.«arxiv-2408.14949».Model`: bounded positive Lebesgue densities on `[a, b]`, i.i.d.
  product measures, Hellinger distance and $L^2$ metric, minimax risk, learning efficiency
  (Definition 1), and the Le Cam two-point positive-risk lower bound.
- `Papers.«arxiv-2408.14949».FiniteStateRates`: Chernoff information, pairwise Chernoff
  exponents, and Proposition 1 (`\label{msfii}`) exponential minimax rates for finite families of
  $n \ge 2$ statistically distinct densities.
- `Papers.«arxiv-2408.14949».KLDivergence`: Kullback–Leibler divergence $K(p \Vert q)$ and
  pseudodistance $d_K(p, q)$, Hellinger–KL comparisons (Footnote 9, `\label{rf}`), internal
  covering and packing numbers (Definitions 2–3), and the finite-mixture KL approximation bound
  (Lemma 1, `\label{sb}`).
- `Papers.«arxiv-2408.14949».MetricEntropy`: Yang–Barron minimax upper bound via Cesàro-averaged
  Bayes predictive mixtures (Proposition 2, `\label{up}`) and Fano minimax lower bound
  (Proposition 3, `\label{down}`).
- `Papers.«arxiv-2408.14949».HolderClass` & `Papers.«arxiv-2408.14949».HolderLowerBound`:
  Hölder-smooth density classes on $[0, 1]$ (Definition 4) and constructive two-sided
  $L^2([0, 1])$ metric entropy bounds $\log N_2(\varepsilon) \asymp \varepsilon^{-1/(n+\alpha)}$
  via dyadic Taylor quantization and smooth dyadic wavelets with Varshamov–Gilbert packing.
- `Papers.«arxiv-2408.14949».HolderRates`: $L^2$–$d_K$ equivalence, two-sided $d_K$ covering
  entropy bounds, and Proposition 4 (`\label{tig}`) polynomial minimax learning rates $t^{-2r /
  (1 + 2r)}$ ($r = n + \alpha$).
- `Papers.«arxiv-2408.14949».TaskAllocation`: CES task-allocation model (Sections 2.1 & 5.1),
  Rényi divergence reduction, and Proposition 5 (`\label{lo}`) maximin CES regret rates for
  $\frac{1}{3} \le \beta < 1$.
- `Papers.«arxiv-2408.14949».ExplorationAndDemand`: exploration of alternatives (Sections 2.2 &
  5.2), Hölder $L^1$–$L^\infty$ interpolation (`\label{hh}`), bathtub level-set maximizer,
  Proposition 6 (`\label{fgg}`), and Section 6 information-demand first-order optimality.
- `Papers.«arxiv-2408.14949».WitnessesAndErrata`: joint intended-domain non-vacuity witnesses on
  `holderDensitySet M α lam n` and finite-state experiments, plus compiling Lean counterexamples
  for source discrepancies documented in `README.md#formalization-notes`.

## Axioms & Correspondence

All exported declarations depend strictly on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or `sorry`.
See `Papers/arxiv-2408.14949/README.md` and `README.md#formalization-notes` for full source
mapping, attribution, and repaired source discrepancies.
-/

public section

namespace Papers.arxiv_2408_14949

end Papers.arxiv_2408_14949
