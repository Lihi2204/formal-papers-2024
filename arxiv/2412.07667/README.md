# A symbolic computational approach to the generalized gambler's ruin problem in one and two dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucy Martinez, *"A symbolic computational approach to the generalized
gambler's ruin problem in one and two dimensions"* (`arXiv:2412.07667v1`, *Journal of Difference
Equations and Applications*, 2025, 1–25). All declarations live in
`namespace Papers.arxiv_2412_07667` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical results in Lucy Martinez, *"A symbolic computational approach to the generalized
gambler's ruin problem in one and two dimensions"* (`arXiv:2412.07667v1`, *Journal of Difference
Equations and Applications*, 2025, 1–25) hold under the standard mathematical reading of each
section. The following minor typographical slips, implicit hypotheses, and notation harmonizations
in the compiled source (`main.tex`, `arXiv:2412.07667v1`) are documented alongside their exact Lean
formalizations:

1. **Section 2.1 (index range bound, `main.tex:257`)**:
   In the derivation of the shifted index domain for $x \in \{a_r + 1, \dots, N + a_r - 1\}$ and
   $1 \le i \le r - 1$, the source writes $a_i > a_1$ and deduces the strict inequality
   $x + a_i - a_r > a_1 + 1$. At $i = 1$ (0-indexed $i = 0$), $a_i = a_1$, so at $x = a_r + 1$
   one has $x + a_1 - a_r = a_1 + 1$ (which still lies in the boundary domain $[a_1 + 1, N + a_r - 1]$
   where $f(a_1 + 1) = 0$). In `Papers/arxiv_2412_07667/GeneralizedOneDim.lean`,
   `shifted_index_mem_domain` proves the sharp non-strict lower bound
   `T.minStep + 1 ≤ x + T.steps i - T.maxStep`.

2. **Section 2.1 (Example 4, `main.tex:271–285`)**:
   For $N = 5$ and $P = [[-2, 1/2], [1, 1/4], [2, 1/4]]$, expanding
   $f(5) = 4 f(3) - 2 f(1) - f(4)$ with $f(1) = d_1$, $f(2) = d_2$, $f(3) = 4 d_1 - d_2$, and
   $f(4) = 5 d_2 - 4 d_1$ gives $18 d_1 - 9 d_2$. Line 279 prints `18d_1 - 9d_1` as a
   typographical slip (which evaluates to $9(1/5) = 9/5 \ne 1$ at the stated solution
   $d_1 = 1/5, d_2 = 13/45$), whereas the subsequent solution uses the intended equations
   $18 d_1 - 9 d_2 = 1$ and $27 d_2 - 34 d_1 = 1$. Both the counterexample inequality
   `18 * (1 / 5 : ℝ) - 9 * (1 / 5 : ℝ) ≠ 1` (`example23_display_typo_counterexample`) and the
   exact linear system (`example23_reduced_system`) are verified in
   `Papers/arxiv_2412_07667/GeneralizedOneDim.lean`. (Lean identifiers `example21Table`,
   `example22_direct_solution`, and `example23_*` correspond to compiled Examples 2, 3, and 4.)

3. **Probability nonnegativity & analytic PGF shift bridges (Sections 1.1, 2.4, 3.4)**:
   - In `OneDimStepTable` (`GeneralizedOneDim.lean`) and `TwoDimStepProbs` (`TwoDim.lean`),
     step probabilities carry explicit nonnegativity (`0 ≤ probs i` and `0 ≤ pL, pU, pR, pB`,
     matching `main.tex:149, 160`). This yields discrete-maximum-principle uniqueness for the
     constant term `PowerSeries.coeff 0 (G x) = 1` without extra circular hypotheses
     (`shiftedGen1DPGF_coeff_zero_rec`, `shiftedGen1DPGF_coeff_one_rec`).
   - Across Sections 1.1 (`Classical.lean`), 2.4 (`GeneralizedOneDim.lean`), and 3.4 (`TwoDim.lean`),
     each unshifted duration PGF recurrence (`F`) and shifted recurrence (`G`) is proved both
     inhabited and uniquely determined (`classicalSymPGF_unique`, `classicalSymShiftedPGF_unique`,
     `gen1DPGF_unique`, `gen1DShiftedPGF`, `gen1DShiftedPGF_satisfies`, `gen1DShiftedPGF_unique`,
     `twoDimSymPGF_unique`, `twoDimSymShiftedPGF`, `twoDimSymShiftedPGF_satisfies`,
     `twoDimSymShiftedPGF_unique`), and rigorously linked via the `PGFShift.lean` analytic binomial
     substitution `t = 1 + z` and derivative identities at `t = 1`
     (`classical_sym_pgf_subst_add_one`, `classical_sym_pgf_deriv_one_eq`,
     `gen1DPGF_subst_add_one`, `gen1DPGF_hasDerivAt_one`, `gen1DPGF_hasSecondDerivAt_one`,
     `twoDimSymPGF_subst_add_one`, `twoDimSymPGF_hasDerivAt_one`, `twoDimSymPGF_hasSecondDerivAt_one`).

4. **Additional minor notation harmonizations**:
   - **Section 1.1 (`main.tex:108`)**: The recurrence
     $g(x) = \frac{1}{2}g(x-1) + \frac{1}{2}g(x+1) + 1$ is printed for $1 < x < N$, whereas it
     holds for all $0 < x < N$ (including $x = 1$, needed when $N = 2$ and to determine $g$
     uniquely; formalized in `IsClassicalSymExpRecurrence`).
   - **Section 2.1 (`main.tex:225`)**: The sentence concluding the right-hand
     boundary discussion prints $f(\ell) = 0$ for $\ell = N, \dots, N + a_r - 1$ immediately
     after stating $f(\ell) = 1$ on the same range (formalized as `HasRightOneBoundary`).
   - **Section 2.4 (`main.tex:336–340`)**: The boundary equations $F(0, t) = 1$, $F(N, t) = 1$
     (and $F(0, z) = 1$, $F(N, z) = 1$) represent $F = 1$ on all absorbing sites
     $[a_1 + 1, 0]$ and $[N, N + a_r - 1]$.
   - **Section 3.1–3.2 (Eq. (9), `main.tex:410–424`)**:
     The bottom boundary weight and probability are denoted $D, f_D$ in prose and $B, p_B$ in the
     recurrence, and compass labels $(p_W, p_N, p_E, p_S)$ correspond to $(p_L, p_U, p_R, p_B)$
     (formalized uniformly via `TwoDimStepProbs`).
   - **Section 3.2 (Theorem 3.1, Eq. (11), `main.tex:441`)**: The double-sum display prints
     indices $(i, j)$ in $\sin(i\ell\pi/M)$ and $\sin(jk\pi/M)$ for a starting point $(x, y)$ with
     $0 \le x, y \le M$ (formalized in `kmetPetkovsekFormula` and `twoDim_sym_exp_eq_kmetPetkovsek`).
   - **Section 3.4 (Eq. (12), `main.tex:508`)**: Boundary conditions $F(0, 0, t) = 1$ and
     $F(M, N, t) = 1$ represent $F = 1$ along all four boundary edges $x \in \{0, M\}$ and
     $y \in \{0, N\}$ (formalized in `IsTwoDimSymPGFRec`).
   - **Appendix A (`GR2dP(M,N,L,U,R,B)`, `main.tex:925`)**: The range $1 \le b \le M - 1$ is a
     typographical slip for $1 \le b \le N - 1$.

## Source & Attribution

- **Title**: *A symbolic computational approach to the generalized gambler's ruin problem in one and two dimensions*
- **Author(s)**: Lucy Martinez
- **Copyright**: Copyright © 2024 Lucy Martinez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07667 (`arXiv:2412.07667v1`); DOI: https://doi.org/10.1080/10236198.2025.2603390; Journal of Difference Equations and Applications (2025), 1-25
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all analytical results, symbolic variable-reduction equivalences, closed-form
formulas, generating-function moment recurrences, asymptotic limits, and symbolic verification
examples in Sections 1–4 and Appendix A of `arXiv:2412.07667v1` under standard Lean axioms:

- **Shared Analytic Helper (`PGFShift.lean`)**: Radius-of-convergence estimate from geometric
  block-decay exit bounds (`summable_exp_decay_radius`), binomial-shift identity `F(1 + z) = G(z)`
  (`binom_tsum_eq_subst_add_one`), and first/second derivative formulas at `t = 1`
  (`binom_hasDerivAt_of_radius`).
- **Section 1.1 (`Classical.lean`)**: Symmetric classical winning probability $f(x) = x / N$
  and expected duration $g(x) = x(N - x)$ (both via boundary-value recurrences and via the
  nearest-neighbor Markov kernel `TauCeti.Probability.integerWalk`), duration probability
  generating function $F(x, t)$ with $t = 1 + z$ shift bridge and
  $\partial_t F(x, 1) = x(N - x)$, Edwards' telescoping derivation for asymmetric winning
  probabilities $f(x) = (1 - (q/p)^x) / (1 - (q/p)^N)$, and the `GGR.txt` evaluations at $N = 10$.
- **Sections 1.2 & 2 (`GeneralizedOneDim.lean`)**: Arbitrary multi-step 1D probability tables
  $P = [[a_1, p_1], \dots, [a_r, p_r]]$ ($a_1 < \dots < a_r$, $a_1 < 0 < a_r$, $p_i \ge 0$,
  $p_r \ne 0$, Example 1), forward-shifted recurrences, index-range bounds, explicit symbolic
  propagation matrices reducing the $(N - 1) \times (N - 1)$ winning-probability and
  expected-duration systems to $a_r \times a_r$ linear systems, duration PGF existence,
  uniqueness, substitution $t \mapsto z + 1$ yielding the first two factorial moment recurrences
  and variance $V(x) = g(x) + h(x) - g(x)^2$, and Examples 2–4.
- **Sections 1.3 & 3 (`TwoDim.lean`)**: 2D rectangular grid boundary-weighted exit probabilities
  and partition of unity via the discrete maximum principle, column-shifted symbolic reduction
  from $(M - 1)(N - 1)$ unknowns to an $(N - 1) \times (N - 1)$ boundary system, a complete
  proof of Kmet and Petkovšek's double-sum formula (Theorem 3.1) for $M = N$ via discrete sine
  Fourier analysis, 2D PGF existence, uniqueness, $t \mapsto z + 1$ substitution, second factorial
  moment recurrence, and the $3 \times 3$ benchmarks from Example 5 and Appendix A
  (`GR2dP`, `GR2dL`).
- **Section 4 & Section 1.4 (`MirrorStep.lean`)**: Symmetric mirror-step gambler's ruin on
  $\{0, \dots, N\}$ with step probabilities $(1 - p)/2, (1 - p)/2, p$ ($0 \le p < 1$), discrete
  maximum principle uniqueness, reflection symmetry $f(x) + f(N - x) = 1$ (Lemma 4.3),
  inhomogeneous three-term reduction, closed-form winning probability formula in terms of
  $(1 \pm \sqrt{p}) / (1 \mp \sqrt{p})$ (Theorem 4.4), large-$N$ limits for fixed $x$, $x = 1$,
  $x = 2$, and $x = N - 2$ (Corollary 4.4.1 and Guesses 1.1, 4.1, 4.2; Examples 6–7), closed-form
  expected duration $(1 - p)^{-1} x(N - x)$ (Theorem 4.5), and Appendix A (`ProbN2`, `ExpN2`) at
  $N = 5, p = 1/3$.

Empirical Maple execution-time tables (Tables 1–3) and the open future-work conjecture on
asymmetric mirror-step probabilities (Conjecture 5.1) are outside the scope of proved theorems.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Shared analytic PGF bridge | `Papers/arxiv_2412_07667/PGFShift.lean` | `summable_exp_decay_radius`, `binom_tsum_eq_subst_add_one`, `binom_hasDerivAt_of_radius` |
| Section 1.1, Appendix A (`GGR.txt`) | `Papers/arxiv_2412_07667/Classical.lean` | `IsClassicalSymProbRecurrence`, `classical_sym_prob_eq`, `classical_sym_exp_eq`, `classicalSymPGF_unique`, `classical_sym_pgf_subst_add_one`, `classical_sym_pgf_deriv_one_eq`, `edwards_diff_pow`, `classical_asym_prob_eq` |
| Sections 1.2, 2.1–2.2, 2.4, Appendix A (`GGR1d.txt`) | `Papers/arxiv_2412_07667/GeneralizedOneDim.lean` | `OneDimStepTable`, `gen1DProbRec_iff_shifted`, `probSymCoeff`, `gen1DProb_iff_reduced_system`, `gen1DExp_iff_reduced_system`, `gen1DShiftedPGF`, `gen1DPGF_subst_add_one`, `gen1D_second_factorial_moment_rec`, `gen1DVariance_of_pgf` |
| Sections 1.3, 3.1–3.2, 3.4, Appendix A (`GGR2d.txt`) | `Papers/arxiv_2412_07667/TwoDim.lean` | `TwoDimStepProbs`, `twoDim_dirichlet_unique`, `twoDimExpRec_iff_shifted`, `twoDimExp_iff_reduced_system`, `kmetPetkovsekFormula`, `twoDim_sym_exp_eq_kmetPetkovsek`, `twoDimSymShiftedPGF`, `twoDimSymPGF_subst_add_one`, `shiftedTwoDimPGF_coeff_two_rec` |
| Sections 1.4, 4.1–4.2, Appendix A (`GGR1dMirror.txt`) | `Papers/arxiv_2412_07667/MirrorStep.lean` | `IsMirrorProbRecurrence`, `mirror_prob_unique`, `mirror_prob_add_symm`, `mirrorProbFormula`, `mirror_prob_eq_formula`, `tendsto_mirrorProbFormula_atTop`, `mirror_exp_eq` |
