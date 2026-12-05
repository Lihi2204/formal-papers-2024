
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.PolynomialRoots
public import Papers.arxiv_2404_08387.BetaExpansion
public import Papers.arxiv_2404_08387.WordCounting
public import Papers.arxiv_2404_08387.TransferOperator
public import Papers.arxiv_2404_08387.WordConcatenation
public import Papers.arxiv_2404_08387.UniformRate
public import Papers.arxiv_2404_08387.AsymptoticDistribution

/-!
# The Asymptotic Distribution of the Scaled Remainder for Pseudo Golden Ratio Expansions

Formalization of `arXiv:2404.08387v1` (*The asymptotic distribution of the scaled remainder for
pseudo golden ratio expansions of a continuous random variable*, by I. Herbst, J. Møller, and
A.M. Svane) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module structure

* `Papers.arxiv_2404_08387.PolynomialRoots`: Appendix B, Lemma B.1, root
  ordering, simplicity, and the normalization constant
  $D(\beta) = \beta^{-(n-1)} \langle v, u \rangle$.
* `Papers.arxiv_2404_08387.BetaExpansion`: Section 1, Section 3, and Appendix A,
  greedy $\beta$-expansions, standard restrictions (Lemmas A.1–A.3), and cylinder intervals
  $I_{J,m}$ (Proposition 3.1).
* `Papers.arxiv_2404_08387.WordCounting`: Section 4, transition matrix $M$,
  Lemma 4.1 ($\langle v, w \rangle = \beta^{n-1}$), and Lemma 4.2 (spectral asymptotics for
  $N_r(m)$).
* `Papers.arxiv_2404_08387.TransferOperator`: Section 1, Section 3, and Section 5, invariant
  density $f_\beta$ (Lemma 5.1), transfer operator iterates $f_m = T^m f$, Tsybakov's total
  variation identity `(5.8)`, and the $L^1$ contraction `(5.9)`.
* `Papers.arxiv_2404_08387.WordConcatenation`: prefix-suffix word decomposition and cardinality
  bounds used in Section 5.
* `Papers.arxiv_2404_08387.UniformRate`: Proposition 5.2, uniform
  convergence rate for iterated Lipschitz probability densities.
* `Papers.arxiv_2404_08387.AsymptoticDistribution`: Theorem 1.1 (`\label{mainthm}`, equations
  `(1.5)` and `(1.6)`), explicit rate corollaries for $n = 2$, $n = 3$, and general $n \ge 2$
  (`(1.7)`), and joint non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2404_08387

end Papers.arxiv_2404_08387
