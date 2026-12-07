# On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.05894` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered definitions, theorems, corollaries, and observations in
`PaperGramianClosure.tex` (`arXiv:2407.05894`) hold as stated. The
three items below record localized discrepancies in an intermediate proof display formula, a
summary table cell, and a surrounding prose remark, together with their compiling Lean
counterexamples on genuine realizable carriers and their amended statements.

1. **Power-of-two factor in standard Maxwellian even moments** (`PaperGramianClosure.tex`,
   Section 6.3, proof of Theorem 6.3, line 899):
   - *Source text*: For the standard Maxwellian $f^{(\mathrm{eq})}(c) =
     (2\pi)^{-1/2} \exp(-c^2 / 2)$ ($\rho = 1, v = 0, \theta = 1$ in Section 3.3), line 899 writes
     $u_n^{(\mathrm{eq})} = \frac{1}{\sqrt{\pi}} \Gamma\left(\frac{n+1}{2}\right)$ for even $n$
     (the variance-$\frac{1}{2}$ normalization rather than $\theta = 1$).
   - *Counterexample & repair*: At $n = 2$,
     `Papers.arxiv_2407_05894.distributionMoment_stdMaxwellian_two_ne_omitted_two_pow`
     (`MomentClosures.lean`) verifies on `maxwellianDensity 1 0 1` that
     $u_2^{(\mathrm{eq})} = 1 \ne \frac{1}{\sqrt{\pi}} \Gamma(\frac{3}{2}) = \frac{1}{2}$, and
     `Papers.arxiv_2407_05894.distributionMoment_stdMaxwellian_even` proves the exact identity
     $u_{2m}^{(\mathrm{eq})} = \frac{2^m}{\sqrt{\pi}} \Gamma(m + \frac{1}{2})$ for all
     $m \in \mathbb{N}$. Note that Theorem 6.3 itself is unaffected, since its proof depends only
     on the vanishing of odd standard Maxwellian moments (`distributionMoment_stdMaxwellian_odd`)
     and the parity of probabilist's Hermite polynomials.

2. **Centered vs. shifted Maxwellian equilibrium preservation for the unextended even Gramian
   closure** (`PaperGramianClosure.tex`, Section 7.3, Table 1 row 3 column 2, line 1134, vs.
   Definition 3.4, lines 376–384, and prose line 1143):
   - *Source text*: Table 1 marks the unextended even Gramian closure ($\chi = 0$) as
     equilibrium-preserving, while line 1143 notes that even-order closures preserve even
     equilibrium distributions such as the centered Maxwellian ($v = 0$). Under Definition 3.4,
     which quantifies over all Maxwellian equilibria with general $(\rho, v, \theta)$, nonzero
     bulk velocity $v \ne 0$ breaks equilibrium reproduction when $\chi = 0$ because the closure
     is not Galilean-invariant.
   - *Counterexample & repair*:
     `Papers.arxiv_2407_05894.isCenteredGaussianEquilibriumPreserving_evenGramianClosure`
     (`EvenClosures.lean`) proves centered Maxwellian preservation ($v = 0$) for all $n \in
     \mathbb{N}$, whereas
     `Papers.arxiv_2407_05894.not_isGaussianEquilibriumPreserving_evenGramianClosure` and
     `Papers.arxiv_2407_05894.evenGramianClosure_two_maxwellian_ne` prove failure for general
     shifted Maxwellians (for instance at $M = 4, n = 2, \rho = 1, v = 1, \theta = 1$, where the
     closure yields $20$ while $u_5^{(\mathrm{eq})} = 26$), and
     `Papers.arxiv_2407_05894.isGaussianEquilibriumPreserving_extendedEvenGramianClosure_iff`
     shows that $\chi = \frac{n+1}{n}$ is the unique parameter preserving all shifted Maxwellians.

3. **Domain of real-rootedness and equilibrium root behavior for the extended odd Gramian closure**
   (`PaperGramianClosure.tex`, Section 7.1, prose following Theorem 7.1, lines 1075–1076, and
   Table 1 row 1 column 5, line 1130):
   - *Source text*: Line 1075 states that arguments analogous to Corollary 6.1 show that both
     factors in $\mathcal{P}_{M+1}^{(\mathrm{ext})}(z) = p_{n-1}(z)\bigl(\widetilde{p}_{n+1}(z) -
     2\chi \frac{\sigma_{n-1,n}}{\sigma_{n-1,n-1}} p_n(z)\bigr)$ have real-valued roots on
     $\mathcal{R}_M$, and line 1076 reports that at Gaussian equilibrium the roots are distinct for
     odd $n = \frac{M+1}{2}$ and have only a double root at $0$ for even $n$. Because the closed
     even moment $u_{2n} = \mathcal{C}_{\mathrm{odd,ext}}^\chi(u)$ can leave the realizable cone
     $\mathcal{R}_{2n}$ ($\sigma_{n,n} \le 0$), the Jacobi weight $\beta_n =
     \sigma_{n,n}/\sigma_{n-1,n-1}$ can become nonpositive, allowing complex conjugate roots in
     the second factor.
   - *Counterexamples & repair*: In `OddClosures.lean`:
     - On the open domain where the closed moment satisfies $\sigma_{n,n} > 0$,
       `Papers.arxiv_2407_05894.hasDistinctRealRoots_factors_extendedOddGramianClosure_of_sigmaDiag_pos`
       and `Papers.arxiv_2407_05894.splits_closureCharPoly_extendedOddGramianClosure_of_sigmaDiag_pos`
       prove that both factors have simple real roots and $\mathcal{P}_{2n}^{(\mathrm{ext})}$
       splits completely over $\mathbb{R}$.
     - At $M = 3$ ($n = 2$), $\chi = \frac{3}{4}$, on the realizable moment vector
       $u = (1, 0, 1, 1) \in \mathcal{R}_3$
       (`mem_realizableMoments_skewCounterexample_three`),
       `closureCharPoly_extendedOddGramianClosure_skewCounterexample_three` and
       `not_isWeaklyHyperbolic_extendedOddGramianClosure_two_three_fourths` show that
       $\mathcal{P}_4^{(\mathrm{ext})}(z) = z\bigl((z - \frac{1}{2})^3 + \frac{5}{8}\bigr)$ does
       not split over $\mathbb{R}$.
     - At $M = 3$ ($n = 2$) on standard Gaussian equilibrium $u = (1, 0, 1, 0) \in \mathcal{R}_3$,
       `rootMultiplicity_zero_extendedOddGramianClosure_two_stdMaxwellian` and
       `not_exists_diag_fluxJacobian_extendedOddGramianClosure_two_stdMaxwellian` show that
       $\mathcal{P}_4^{(\mathrm{ext})}(z) = z^4$ has root $0$ of multiplicity $4$ and a
       non-diagonalizable flux Jacobian.
     - At $M = 5$ ($n = 3$ odd) on standard Gaussian equilibrium
       $u = (1, 0, 1, 0, 3, 0) \in \mathcal{R}_5$ (for any $\chi \in \mathbb{R}$, including the
       gauge-invariant choice $\chi = \frac{2}{3}$),
       `closureCharPoly_extendedOddGramianClosure_three_stdMaxwellian` and
       `not_isWeaklyHyperbolic_extendedOddGramianClosure_three` show that
       $\mathcal{P}_6^{(\mathrm{ext})}(z) = (z^2 - 1)(z^4 - 3)$ has two non-real imaginary roots
       $\pm i\,3^{1/4}$ and therefore does not split over $\mathbb{R}$.

## Source & Attribution

- **Title**: *On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials*
- **Author(s)**: Eda Yilmaz, Georgii Oblapenko, Manuel Torrilhon
- **Copyright**: Copyright © 2024 Eda Yilmaz, Georgii Oblapenko, Manuel Torrilhon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05894 (`arXiv:2407.05894v2`); DOI: https://doi.org/10.1137/24m1679069; *SIAM Journal on Applied Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, observations, explicit low-order
closure formulas ($M = 3, 4, 5, 6$), analytical test-distribution properties, and realizability
boundary singularity thresholds from Sections 2–8 and Appendices A–B of `arXiv:2407.05894` are
formalized inside `namespace Papers.arxiv_2407_05894` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses. The
discretized numerical experiments and error/condition-number plots in Section 8 (Figures 1–7) are
empirical benchmarks rather than mathematical theorems and are omitted accordingly.

Three localized statement or formula discrepancies in surrounding prose, a proof display equation,
and Table 1 are documented in `## Formalization Notes`, each paired with a compiling Lean
counterexample on genuine realizable carriers and a sharp amended theorem.

## Section-to-Module Mapping

| Source section | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Appendix A (Schur-Complement) | `Papers/arxiv_2407_05894/StructurePreserving.lean` | Schur complement $S = D - C^{\mathsf{T}} A^{-1} B$, block-shear inverse factorization, determinant and bilinear-form identities, and partitioned positive definiteness. |
| Section 2 & Section 4, Def. 4.1 (Moment Closures & Gramian Matrix) | `Papers/arxiv_2407_05894/StructurePreserving.lean` | Kinetic distribution densities $f : \mathbb{R} \to \mathbb{R}$, polynomial moments $u_k$, Gramian matrices $G_n$, equivalence $u \in \mathcal{R} \iff G_{\lfloor M/2 \rfloor}(u) \succ 0$ via Hamburger's theorem and Gaussian deconvolution/mollification, openness of $\mathcal{R}$, and $C^\infty$ moment closures. |
| Appendix B (Interlacing Theorem) | `Papers/arxiv_2407_05894/Interlacing.lean` | Strict Cauchy interlacing / Poincaré separation theorem, $b = 0$ degenerate spectrum split, symmetric tridiagonal Jacobi matrices, three-term characteristic recurrence, and strict root interlacing for $(p_n, p_{n+1})$ and $(p_n, \widehat{p}_{n+1})$ for $\chi > -1$ (with sharpness at $\chi = -1$). |
| Section 3 (Structure-preserving Moment Closures) | `Papers/arxiv_2407_05894/MomentClosures.lean` | Moment flux $F(U)$, Kostant companion flux Jacobian $DF(U)$, characteristic polynomial $\mathcal{P}_{M+1}(z; U)$, strict/weak hyperbolicity, Vandermonde eigenvector diagonalization, density/velocity/temperature gauge action, Theorem 3.1 (`isGaugeInvariantClosure_iff_charPoly_conditions`), Maxwellian equilibria, and `IsStructurePreserving`. |
| Section 4 (Orthogonal Polynomials) & polynomial calculus | `Papers/arxiv_2407_05894/OrthogonalPolynomials.lean` | Determinantal (`gramianDetPoly`) and Schur-complement (`gramianOrthPoly`) monic orthogonal polynomials $p_n$, residual scalars $\sigma_{k,k}, \sigma_{k,k+1}, \sigma_{k-1,k+1}$, auxiliary polynomial $\widetilde{p}_{n+1}$, three-term recurrence bridge to `monicThreeTermPoly`, moment-gradient operator identities, and probabilist's Hermite identification on standard Gaussian moments. |
| Sections 5 & 6 (Gramian & Extended Even Gramian Closures) | `Papers/arxiv_2407_05894/EvenClosures.lean` | Even Gramian closure (Theorem 5.1, Corollary 5.1, Galilean non-invariance, centered vs. shifted Maxwellian behavior) and extended even Gramian closure (Theorem 6.1, Corollary 6.1 for $\chi > -1$ with $\chi = -1$ sharpness, Theorem 6.2 & uniqueness of $\chi = \frac{n+1}{n}$, Theorem 6.3, and `isStructurePreserving_extendedEvenGramianClosure`). |
| Sections 7 & 8 (Odd Case & Numerical Case Studies) | `Papers/arxiv_2407_05894/OddClosures.lean` | Simple odd Gramian (QMOM) closure, extended odd Gramian closure (Theorem 7.1, factor root simplicity on $\sigma_{n,n} > 0$, real-carrier counterexamples at $M = 3$ and $M = 5$, Theorem 7.2 & uniqueness of $\chi = \frac{n+1}{2n}$, Observation 7.1), bimodal Maxwellian, Mott–Smith shock, and electron-hole densities, and Section 8.4 $m$-Dirac Gramian singularity thresholds. |
