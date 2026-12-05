module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12198.SylvesterDiscriminant
public import Papers.arxiv_2406_12198.AnalyticPreliminaries
public import Papers.arxiv_2406_12198.HomotopyCurves
public import Papers.arxiv_2406_12198.FundamentalTheorem
public import Papers.arxiv_2406_12198.IntersectionAndResultants
public import Papers.arxiv_2406_12198.HomotopyAlgorithm

/-!
# On the BCSS Proof of the Fundamental Theorem of Algebra

Lean 4 formalization of J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra*
(`arXiv:2406.12198`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and strictly without importing `Complex.isAlgClosed` (so the Blum--Cucker--Shub--Smale
homotopy continuation proof of the Fundamental Theorem of Algebra is completely non-circular).

## Module overview

* `Papers.«arxiv-2406.12198».SylvesterDiscriminant` — root multiplicity characterizations via
  polynomial division and iterated derivatives (`\label{prop:mult}`), coefficient-vector
  correspondence, row-based Sylvester matrix and resultant (`\label{prop:mat}`), discriminant
  polynomial `Δ_d` and cyclotomic evaluation
  `Res_{d, d - 1}(x^d - 1, d x^(d - 1)) = (-1)^(d - 1) d^d` (`\label{prop:cyclo}`), discriminant
  locus `Σ_d`, nonvanishing resultant/discriminant common-root and simplicity criteria
  (`\label{lemma:disc}`), and the Weak Fundamental Theorem of Algebra (`\label{prop:weak}`).
* `Papers.«arxiv-2406.12198».AnalyticPreliminaries` — real-analytic path-connectedness of complex
  hypersurface complements `(ℂ^N \ Z(g))` (`\label{prop:con}`), the Cauchy--Fujiwara root radius
  `rojasRootRadius` together with its monomial boundary counterexample and sharp open/closed-disk
  repairs (`\label{lemma:bound}`), the Extreme Value Theorem (`\begin{evt}`), and the analytic
  Implicit Function Theorem for complex and real-slice parameters (`\begin{ift}`).
* `Papers.«arxiv-2406.12198».HomotopyCurves` — the degree-one base case, explicit `d`-th roots of
  unity via `Complex.exp`, compactness of the homotopy incidence graph, and the
  `(P_0)`/`(P_1)`/`(P_2)` connectedness proof of the Fundamental Theorem of Algebra for `f ∉ Σ_d`
  (Section 2.1).
* `Papers.«arxiv-2406.12198».FundamentalTheorem` — gluing local implicit-function branches into `d`
  global real-analytic root curves on `[a, b]` and `[0, 1)`, linear perturbation out of `Σ_d`
  (Section 2.2), and the headline Fundamental Theorem of Algebra (`\begin{fta}`):
  `fundamental_theorem_of_algebra`, `fundamental_theorem_of_algebra_sum_rootMultiplicity`, and
  `fundamental_theorem_of_algebra_factorization`.
* `Papers.«arxiv-2406.12198».IntersectionAndResultants` — geometric intersection multiplicity of
  root-curve endpoints as `t → 1⁻`, equality with algebraic `Polynomial.rootMultiplicity` and path
  independence (Section 3), the resultant converse (`\label{lemma:conv}`), and the two-way resultant
  and discriminant equivalences.
* `Papers.«arxiv-2406.12198».HomotopyAlgorithm` — the straight-line homotopy
  `H(t, x) = (1 - t)(x^d - 1) + t f(x)`, the algebraic incidence variety, the Euler--Newton
  predictor--corrector iteration, Smale approximate roots (`IsSmaleApproxRoot`),
  predictor--corrector Smale convergence when the homotopy line avoids `Σ_d` (Section 4), and
  concrete intended-domain witnesses (`x^2 - 4` and `(x - 1)^2`).

## Formalization notes

Two minor boundary hypotheses noted during formalization (the `f(x) = x^d` boundary case of
`\label{lemma:bound}` where `rojasRootRadius d (X ^ d) = 0`, and explicit nonemptiness `S.Nonempty`
in `\begin{evt}`) are documented with machine-checked counterexamples and sharp repairs in
`README.md#formalization-notes`.
-/

assert_not_exists Complex.isAlgClosed
