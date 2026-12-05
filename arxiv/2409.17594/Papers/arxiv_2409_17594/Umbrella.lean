module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17594.AlphaBernstein
public import Papers.arxiv_2409_17594.KantorovichOperators
public import Papers.arxiv_2409_17594.AffineAndConvergence
public import Papers.arxiv_2409_17594.BivariateRates
public import Papers.arxiv_2409_17594.Counterexamples

/-!
# Fractional $\alpha$-Bernstein–Kantorovich Operators of Order $\beta$ (`arXiv:2409.17594v1`)

Formalization of Jaspreet Kaur, Meenu Goyal, and Khursheed J. Ansari, *"Fractional
$\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new construction and approximation
results"*, `arXiv:2409.17594v1` (`https://arxiv.org/abs/2409.17594`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Organization

- `Papers.arxiv_2409_17594.AlphaBernstein`: Section 1 real and complex Euler Gamma and Beta
  integral identities, Riemann–Liouville fractional integral cell representation
  (`riemannLiouvilleIntegral_cell_eq`), $\alpha$-Bernstein basis polynomials $b_{n, k}^\alpha(x)$,
  operator $T_{n, \alpha}$ (`alphaBernsteinOp`), moments $e_0, e_1, e_2$, uniform convergence
  `tendsto_alphaBernsteinOp`, and fourth central moment bound.
- `Papers.arxiv_2409_17594.KantorovichOperators`: Classical Bernstein–Kantorovich operator $K_n$
  (`bernsteinKantorovichOp`, `bernsteinKantorovichOp_eq_sum_cell_integral`), univariate fractional
  $\alpha$-Bernstein–Kantorovich operator $K_{n, \alpha}^\beta$ (`fracAlphaBernsteinKantorovichOp`,
  `tendsto_fracAlphaBernsteinKantorovichOp`), affine-preserving operator
  $A_{n, \alpha}^\beta : C([0, 2], \mathbb{R}) \to_p C([0, 1], \mathbb{R})$
  (`affineFracKantorovichOp`), bivariate operator
  $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2} : C(I^2, \mathbb{R}) \to_p C(I^2, \mathbb{R})$
  (`bivariateFracKantorovichOp`), special-case reductions
  (`bivariateFracKantorovichOp_beta_one_one`, `bivariateFracKantorovichOp_all_one`), tensor
  factorization, and Section 3 Lemma 2 moments.
- `Papers.arxiv_2409_17594.AffineAndConvergence`: Section 2 Lemma 1, Theorem 1, and Corollary 1
  for $A_{n, \alpha}^\beta$; Section 3 Theorem 2 (Volkov uniform convergence), Definitions 4–5 and
  Theorems 3–4 (complete and partial modulus-of-continuity bounds), and Definition 6 / Theorem 6
  (`IsBivariateLipschitz` characterization and `IsAdditiveBivariateLipschitz` convergence rate).
- `Papers.arxiv_2409_17594.BivariateRates`: Section 3 Theorem 5 (bivariate Voronovskaya
  asymptotic formula), Definition 7, Eq. (3.4), and Theorem 7 (Peetre $K_2$-functional and
  second-order modulus-of-smoothness rates via $\hat{K}_{n, m, \alpha_1, \alpha_2}^{\beta_1,
  \beta_2}$), Theorem 8 (product Voronovskaya identity), and Section 4 Examples 1–3 across all
  plotted parameter regimes with interior non-vacuity witnesses.
- `Papers.arxiv_2409_17594.Counterexamples`: Formal counterexamples on canonical carriers for the
  five printed statement discrepancies documented in `Papers/arxiv_2409_17594/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

end Papers.arxiv_2409_17594
