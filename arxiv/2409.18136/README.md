# Inequalities for Exponential Polynomials with Applications to Moment Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of
*"Inequalities for exponential polynomials with applications to moment sequences"*
(`arXiv:2409.18136v1`).

## Source & Attribution

- **Title**: *Inequalities for exponential polynomials with applications to moment sequences*
- **Author(s)**: Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev
- **Copyright**: Copyright © 2024 Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev
  (retained by the authors under the license)
- **Source**: [https://arxiv.org/abs/2409.18136](https://arxiv.org/abs/2409.18136)
  (`arXiv:2409.18136v1`); published version in *Arkiv för Matematik* (2026), DOI:
  [https://doi.org/10.4310/arkiv.2026.v64.n2.a5](https://doi.org/10.4310/arkiv.2026.v64.n2.a5)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2409_18136/` and
  `Papers/arxiv_2409_18136.lean`) contains an AI-generated Lean 4 formalization adapted from
  the source preprint, including Lean 4 translations of definitions, statements, proofs, and
  associated documentation (`README.md`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Module & Theorem Map

- [`Papers/arxiv_2409_18136.lean`](Papers/arxiv_2409_18136/): umbrella module re-exporting all
  eight submodules.
- [`Basic.lean`](Papers/arxiv_2409_18136/Basic.lean) (Section 1): differential operators `expDiffStep` / `expDiffOp`
  (`main.tex:158-161`, `\eqref{neuLa}`), solution space `expPolySpace` (`main.tex:173-176`,
  `\eqref{solutspace}`), fundamental function `fundamentalFun` ($\Phi_{\Lambda_n}$), Cauchy
  existence and uniqueness `existsUnique_fundamentalFun` / `fundamentalFun_unique`
  (`main.tex:190-198`), permutation invariance `fundamentalFun_perm`, conjugation symmetry
  `fundamentalFun_conj`, polynomial specialization `fundamentalFun_zero_params`, and entire
  real-analyticity `analyticOnNhd_fundamentalFun`.
- [`Basis.lean`](Papers/arxiv_2409_18136/Basis.lean) (Sections 1 and 4): Taylor coefficient formula
  `iteratedDeriv_fundamentalFun_zero_taylor` (`main.tex:888-893`, `\eqref{eqTaylorcoeffphi}`),
  non-degeneracy characterization `iteratedDeriv_succ_fundamentalFun_eq_zero_iff`
  ($\Phi_{\Lambda_n}^{(n+1)} \equiv 0 \iff \Lambda_n = 0$), Cauchy basis `basisFun` /
  `expPolyBasis` ($b_k(x) = k! \Phi_{\Lambda_n}^{(n-k)}(x)$, `main.tex:202-213`), dimension
  `finrank_expPolySpace`, entire real-analyticity `analyticOnNhd_of_mem_expPolySpace`, and the
  monomial-exponential basis `monomExpFun_mem_expPolySpace_iff` / `monomExpBasis` together with
  the pairwise-distinct exponential basis `expBasisOfInjective` / `mem_expPolySpace_iff_mem_span_exp`
  (`main.tex:164-170`, `main.tex:784-798`).
- [`ConvolutionAndMain.lean`](Papers/arxiv_2409_18136/ConvolutionAndMain.lean) (Sections 1–2): integration-by-parts and
  monomial identities `integral_pow_mul_iteratedDeriv_fundamentalFun` (`main.tex:360-364`,
  `\eqref{eqNew}`) and `factorial_mul_iteratedDeriv_fundamentalFun_eq` (`main.tex:333-337`,
  `\eqref{eqnew0}`), polynomial convolution representation `convolutionIdentity` /
  `convolutionIdentity_re` (`main.tex:310-328`, `ThmMain0`), comparison inequalities and sharp iff
  characterization `polynomial_ineq_of_nonneg` / `polynomial_strict_ineq_of_nonneg` /
  `polynomial_strict_ineq_iff` (`main.tex:217-238`, `ThmMain1`), Hankel matrix positivity and
  sharp iff characterization `hankelMatrix_posSemidef` / `hankelMatrix_posDef` /
  `hankelMatrix_posDef_iff` (`main.tex:242-267`, `ThmMain2`), two-sided extensions
  `polynomial_ineq_twoSided` / `polynomial_strict_ineq_twoSided` /
  `hankelMatrix_posSemidef_twoSided` / `hankelMatrix_posDef_twoSided` /
  `hankelMatrix_posDef_twoSided_iff` (`main.tex:541-568`, `ThmMain12plus`), and `Example0`
  (`example0_fundamentalFun`, `example0_matrix_det_eq`, `example0_matrix_det_neg`,
  `example0_matrix_det_zero`, `example0_matrix_det_pos`, `example0_hankel_zero_neg`,
  `example0_secondDeriv_eq`, `example0_secondDeriv_neg`, `example0_secondDeriv_zero`,
  `example0_secondDeriv_pos`, `example0_log_sqrt5_add_3_approx`, `example0_two_log_two_approx`,
  `main.tex:516-536`).
- [`MomentSequence.lean`](Papers/arxiv_2409_18136/MomentSequence.lean) (Abstract, Sections 1–2): truncated moment sequence
  representation `exists_measure_momentSeq_eq` and $a = 0$ specialization
  `exists_measure_momentSeq_eq_zero_left` (`main.tex:97-106`, `main.tex:271-283`, `ThmMain3`) via
  M. Riesz's positive linear functional extension (`riesz_extension`) and the
  Riesz–Markov–Kakutani representation theorem (`RealRMK.rieszMeasure`).
- [`ExtendedChebyshev.lean`](Papers/arxiv_2409_18136/ExtendedChebyshev.lean) (Section 3): conjugation-closure
  characterization `star_comp_mem_expPolySpace_iff` (`main.tex:588-600`), real-valuedness
  `fundamentalFun_im_eq_zero_of_conj` and sharp equivalence `fundamentalFun_im_eq_zero_iff_conj`
  (`main.tex:602-606`, `Prop1`), extended Chebyshev space property and positivity for real
  exponents `IsExtendedChebyshevSpace` / `finite_zeros_of_isExtendedChebyshevSpace` /
  `isExtendedChebyshevSpace_of_real` / `isExtendedChebyshevSpace_Ico_of_real` /
  `fundamentalFun_pos_of_real` (`main.tex:613-618`, `Prop2`), and positivity, monotonicity, and
  log-concavity on extended Chebyshev spaces `fundamentalFun_pos_of_chebyshev` /
  `deriv_div_fundamentalFun_antitoneOn` / `deriv_div_fundamentalFun_strictAntiOn` /
  `secondDeriv_mul_le_deriv_sq_of_chebyshev` / `secondDeriv_mul_lt_deriv_sq_of_chebyshev`
  (`main.tex:623-635`, `ThmMicc`).
- [`TuranInequalities.lean`](Papers/arxiv_2409_18136/TuranInequalities.lean) (Sections 1 and 3): Turán submatrix
  `turanSubmatrix` / `turanSubmatrix_eq_submatrix_hankelMatrix_even`, Turán-type upper bound
  `turan_ineq_fundamentalFun` (`main.tex:686-697`, `ThmMain4`) and combined two-sided sandwich
  `turan_sandwich_fundamentalFun` (`main.tex:289-298`), and `Example1` (`example1_fundamentalFun`,
  `example1_fourthDeriv_re`, `example1_fourthDeriv_pos`, `example1_chebyshev`,
  `example1_ratio_eq`, `example1_ratio_bounds`, `example1_neg_point`,
  `example1_ratio_neg_point_approx`, `example1_hankelMatrix_not_posDef_neg_point`,
  `main.tex:725-750`).
- [`Monotonicity.lean`](Papers/arxiv_2409_18136/Monotonicity.lean) (Section 4): first-derivative positivity criterion
  `firstDeriv_pos_iff_exists_nonneg_of_real` (`main.tex:759-764`, `Prop3`, generalized to
  $n \ge 1$), second-derivative recurrence `secondDeriv_fundamentalFun_eq` (`main.tex:848-850`,
  `\eqref{seconddeerid}`), pairwise positivity criterion and iff characterization
  `deriv_and_secondDeriv_pos_of_add_nonneg` / `deriv_and_secondDeriv_pos_iff_of_add_nonneg`
  (`main.tex:807-816`, `Prop4`), iterated disjoint-pair derivative positivity
  `iteratedDeriv_pos_of_disjoint_pairs` / `third_and_fourthDeriv_pos_of_two_pairs`
  (`main.tex:856-866`), symmetric-exponent corollary `IsSymmetricFreq` /
  `iteratedDeriv_nonneg_of_symmetric` (`main.tex:870-874`), and necessary trace conditions
  `sum_re_nonneg_of_iteratedDeriv_succ_nonneg` /
  `sum_im_eq_zero_and_re_nonneg_of_iteratedDeriv_succ_nonneg` /
  `sum_nonneg_of_iteratedDeriv_succ_nonneg` (`main.tex:879-882`).
- [`Counterexamples.lean`](Papers/arxiv_2409_18136/Counterexamples.lean): compiling counterexamples on the shared paper
  carriers for the unamended source statements documented under `## Formalization Notes`.

## Formalization Notes

The subsections below document places where the exact compiled statements in
`main.tex` (`arXiv:2409.18136v1`) require minor endpoint,
nondegeneracy, or translation side conditions to hold in full generality. Every discrepancy is
witnessed by a compiling zero-`sorry` counterexample theorem on the shared exponential-polynomial
and Borel-measure carriers in [`Counterexamples.lean`](Papers/arxiv_2409_18136/Counterexamples.lean).

### `ThmMain1` (`main.tex:217-238`) — strict `>` fails at $x = 0$ and when $\Lambda_n = 0$

- **Discrepancy**: `ThmMain1` (`main.tex:217-238`) states strict inequality
  $\sum_{k=0}^n a_k k! \Phi_{\Lambda_n}^{(n-k)}(x) > R(x)$ for all $x \in [0, B]$ and arbitrary
  $\Lambda_n \in \mathbb{C}^{n+1}$ whenever $R \ne 0$ and $R \ge 0$ on $[0, B]$. At $x = 0$, the
  Cauchy initial conditions $\Phi_{\Lambda_n}^{(n-k)}(0) = \delta_{k,0}$ make both sides equal to
  $a_0 = R(0)$ for every $\Lambda_n$ and every $R$. When $\Lambda_n = 0$,
  $\Phi_0^{(n+1)} \equiv 0$, so $k! \Phi_0^{(n-k)}(x) = x^k$ and both sides are identically equal
  on all of $[0, B]$ (matching the non-strict inequality $\ge$ written in the Abstract,
  `main.tex:88-95`).
- **Counterexamples**: `Papers.arxiv_2409_18136.erratum_thmMain1_at_zero` ($n = 1$,
  $\Lambda_1 = (0, 1)$, $B = 1$, $R = 1$, $x = 0$) and
  `Papers.arxiv_2409_18136.erratum_thmMain1_zero_params` ($n = 1$, $\Lambda_1 = (0, 0)$, $B = 1$,
  $R = 1$, $x = 1$).
- **Repaired formalization**: `Papers.arxiv_2409_18136.polynomial_ineq_of_nonneg` proves $\ge$ on
  $[0, B]$ unconditionally, `Papers.arxiv_2409_18136.polynomial_strict_ineq_of_nonneg` proves $>$
  on $(0, B]$ when $\Lambda_n \ne 0$, and `Papers.arxiv_2409_18136.polynomial_strict_ineq_iff`
  proves that $>$ holds at $x \in [0, B]$ if and only if $\Lambda_n \ne 0$ and $x \ne 0$.

### `ThmMain2` (`main.tex:242-267`) and `ThmMain12plus` (`main.tex:541-568`) — positive definiteness fails at $x = 0$ and when $\Lambda_n = 0$ for $k \ge 1$

- **Discrepancy**: `ThmMain2` (`main.tex:242-267`) and the second part of `ThmMain12plus`
  (`main.tex:541-568`) assert that $H_{n,k}(x)$ is positive definite for every $x \in [0, B]$
  (resp. $[A, B]$) and arbitrary $\Lambda_n \in \mathbb{C}^{n+1}$. When $k \ge 1$, the Cauchy
  initial conditions at $x = 0$ annihilate every entry of $H_{n,k}(0)$ except $(0, 0)$, so
  $H_{n,k}(0)$ is singular; when $\Lambda_n = 0$ and $k \ge 1$,
  $p^T H_{n,k}(x) p = (\sum_{r=0}^k p_r x^r)^2$ vanishes on a nonzero vector $p$ for every $x$.
- **Counterexamples**: `Papers.arxiv_2409_18136.erratum_thmMain2_at_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain2_zero_params`,
  `Papers.arxiv_2409_18136.erratum_thmMain12plus_at_zero`, and
  `Papers.arxiv_2409_18136.erratum_thmMain12plus_zero_params`.
- **Repaired formalization**: `Papers.arxiv_2409_18136.hankelMatrix_posSemidef` and
  `Papers.arxiv_2409_18136.hankelMatrix_posSemidef_twoSided` establish `Matrix.PosSemidef` on all
  of $[0, B]$ and $[A, B]$; `Papers.arxiv_2409_18136.hankelMatrix_posDef` and
  `Papers.arxiv_2409_18136.hankelMatrix_posDef_twoSided` establish `Matrix.PosDef` for $x \ne 0$
  when $\Lambda_n \ne 0$; and `Papers.arxiv_2409_18136.hankelMatrix_posDef_iff` and
  `Papers.arxiv_2409_18136.hankelMatrix_posDef_twoSided_iff` prove that `Matrix.PosDef` holds if
  and only if $k = 0$ or ($\Lambda_n \ne 0$ and $x \ne 0$).

### `ThmMain3` (`main.tex:271-283`) — body display omits the shift $t - a$ in $\int_a^b (t - a)^k\, d\nu(t)$

- **Discrepancy**: The displayed moment equation in `ThmMain3` (`main.tex:278-282`) reads
  $\int_a^b k!\, \Phi_{\Lambda_n}^{(n-k)}(x - a)\, d\mu(x) = \int_a^b t^k\, d\nu(t)$, whereas the
  Abstract (`main.tex:105-106`) and the translation $t = x - a$ in the proof (`main.tex:468-470`)
  yield $\int_a^b (t - a)^k\, d\nu(t)$. With unshifted $t^k$, no nonnegative measure $\nu$
  supported on $[a, b]$ satisfies the moment equations in general when $a \ne 0$.
- **Counterexample**: `Papers.arxiv_2409_18136.erratum_thmMain3_unshifted_moments` ($n = 1$,
  $\Lambda_1 = (-1, 1)$, $B = 2$, $[a, b] = [1, 2]$, $\mu = \delta_1$).
- **Repaired formalization**: `Papers.arxiv_2409_18136.exists_measure_momentSeq_eq` proves the
  shifted moment representation $\int_a^b (t - a)^k\, d\nu(t)$ for all $a, b \in \mathbb{R}$ with
  $b - a \le B$, and `Papers.arxiv_2409_18136.exists_measure_momentSeq_eq_zero_left` gives the
  unshifted $a = 0$ case on $[0, b]$.

### `Example0` (`main.tex:516-536`) — vanishing at the right endpoints of the negativity intervals

- **Discrepancy**: `Example0` (`main.tex:530` and `main.tex:533-534`) states that $\det H_{1,1}(x)$
  is negative on the closed interval $[0, \ln(\sqrt{5} + 3)]$ and $\Phi_{\Lambda_1}''(x)$ is
  negative on $[0, 2\ln 2]$. At the right endpoints $x = \ln(\sqrt{5} + 3)$ and $x = 2\ln 2$, both
  functions vanish, so strict negativity `< 0` holds on the half-open intervals
  $[0, \ln(\sqrt{5} + 3))$ and $[0, 2\ln 2)$ (and non-strict `≤ 0` on the closed intervals).
- **Counterexamples**: `Papers.arxiv_2409_18136.erratum_example0_det_right_endpoint` and
  `Papers.arxiv_2409_18136.erratum_example0_secondDeriv_right_endpoint`.
- **Repaired formalization**: `Papers.arxiv_2409_18136.example0_matrix_det_neg`,
  `Papers.arxiv_2409_18136.example0_matrix_det_zero`,
  `Papers.arxiv_2409_18136.example0_secondDeriv_neg`, and
  `Papers.arxiv_2409_18136.example0_secondDeriv_zero`.

### `ThmMain4` (`main.tex:686-697`) — requires $n \ge 2$, $\Lambda_n \ne 0$, and $x \in (0, B]$

- **Discrepancy**: `ThmMain4` (`main.tex:686-697`) asserts
  $(\Phi_{\Lambda_n}'(x))^2 < \frac{n}{n-1}\, \Phi_{\Lambda_n}''(x)\, \Phi_{\Lambda_n}(x)$
  for all $x > 0$, assuming only conjugate symmetry, $B > 0$, and
  $\Phi_{\Lambda_n}^{(n+1)} \ge 0$ on $[0, B]$. For $n = 0$ the factor $n/(n - 1)$ equals $0$, and
  for $n = 1$ it divides by $0$; for $\Lambda_n = 0$ (e.g., $n = 2$), $\Phi_0(x) = x^2 / 2$ attains
  equality for all $x > 0$; and when $\Phi_{\Lambda_n}^{(n+1)} \ge 0$ holds only on $[0, B]$, the
  inequality can fail at points $x > B$.
- **Counterexamples**: `Papers.arxiv_2409_18136.erratum_thmMain4_n_zero`,
  `Papers.arxiv_2409_18136.erratum_thmMain4_n_one`,
  `Papers.arxiv_2409_18136.erratum_thmMain4_zero_params`, and
  `Papers.arxiv_2409_18136.erratum_thmMain4_outside_Icc`.
- **Repaired formalization**: `Papers.arxiv_2409_18136.turan_ineq_fundamentalFun` proves strict
  inequality for $2 \le n$, $\Lambda_n \ne 0$, and $x \in (0, B]$.

### `Prop4` (`main.tex:807-816`) — requires $n \ge 2$ or $\Lambda_n \ne 0$

- **Discrepancy**: `Prop4` (`main.tex:807-816`) omits $n \ge 2$ (or $\Lambda_n \ne 0$ when
  $n = 1$). When $n = 1$ and $\Lambda_1 = (0, 0)$, distinct indices $0 \ne 1$ satisfy
  $\lambda_0 + \lambda_1 = 0 \ge 0$, yet $\Phi_{(0,0)}(x) = x$ has $\Phi_{(0,0)}''(x) = 0$ for all
  $x > 0$.
- **Counterexample**: `Papers.arxiv_2409_18136.erratum_prop4_n_one_zero_params`.
- **Repaired formalization**: `Papers.arxiv_2409_18136.deriv_and_secondDeriv_pos_of_add_nonneg`
  proves positivity under $2 \le n \lor \Lambda_n \ne 0$, and
  `Papers.arxiv_2409_18136.deriv_and_secondDeriv_pos_iff_of_add_nonneg` proves that
  $2 \le n \lor \Lambda_n \ne 0$ is both necessary and sufficient.
