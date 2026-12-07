# Formalization of General Theta Relations, Addition Formulas, and Theta Constants Identities (`arXiv:2412.06076v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Kiyoshi Sogo's paper *Theory of general theta relations, addition formulas, and theta constants identities* (`arXiv:2412.06076v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or conditional conjectures.

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the Lean 4 formalization of Kiyoshi Sogo, *Theory of general theta relations, addition formulas, and theta constants identities* (`arXiv:2412.06076v1`, `main.tex`), together with their adjusted formulations and genuine-carrier counterexamples proved under standard Lean axioms.

### 1. Dual-Character Formula on $L / L_1$ (`main.tex` line 318, `eq. (2.17)`)

- **Compiled statement**: In Section 2.3 (`main.tex` lines 317–321, `eq. (2.17)`), for $L_1 = \mathbb{Z}^{ng}$, $L_2 = \mathbb{Z}^{ng} S_n$, and $L = L_1 + L_2$, the paper writes
  $$\chi(\xi) = \mathbf{e}\!\left[\sum_{j=1}^n \xi_j \cdot a''\right], \qquad a'' \in \frac{1}{\lambda}\mathbb{Z}^g,$$
  and states that $\chi$ runs over the Pontryagin dual of $L / L_1$ as $a''$ runs over representatives of $\frac{1}{\lambda}\mathbb{Z}^g / \mathbb{Z}^g$.
- **Note**: For any $n \ge 3$ and $g \ge 1$ (so $\lambda = \mathrm{cycleNumber}(n) \ge 2$), the map $\xi \mapsto \mathbf{e}[\sum_{j=1}^n \xi_j \cdot a'']$ is non-trivial on $L_1 = \mathbb{Z}^{ng}$ itself: on the basis element $\xi = (e_1, 0, \dots, 0) \in L_1$ and $a'' = (1/\lambda, 0, \dots, 0)$, it evaluates to $\mathbf{e}[1/\lambda] \neq 1$, so it does not descend to a character of $L / L_1$.
- **Counterexample and formalization**:
  - Counterexample on `latticeL1 n g` for all $n \ge 3, g \ge 1$: `Papers.arxiv_2412_06076.eq_2_17_nontrivial_on_latticeL1` (`Papers/arxiv_2412_06076/ErrataCounterexamples.lean`).
  - Adjusted formulation: Using `dualCharMultiplier n` ($c(n) = 1$ for even $n$ and $(n + 1)/2$ for odd $n$), the characters of $L / L_1$ are parametrized bijectively by `dualCharOfZMod` and `dualCharEquiv` (`Papers/arxiv_2412_06076/Lattices.lean`), mapping $x \in L$ to $\mathbf{e}[c(n)\lambda\, x_0 \cdot a'']$. On $\eta + \zeta$ with $\eta = p S_n \in L_2$ and diagonal representative $\zeta = (a', \dots, a')$, `dualCharOfZMod_eval_reflection` evaluates to $\mathbf{e}[\sum_{j=1}^n p_j \cdot a'' + c(n)\lambda\, a' \cdot a'']$.

### 2. Diagonal Phase Sign for Odd $n \ge 3$ in `(Theorem modified)`, `(Corollary modified)`, and Section 3 (`n = 3`) Identities

- **Compiled statements**:
  1. In Section 2.3 (`main.tex` lines 486–506, `eqs. (2.34)–(2.35)`, `(Theorem modified)` and `(Corollary modified)`, as well as lines 391–426, `eqs. (2.25)` and `(2.27)`, `(Theorem)` and `(Corollary)`), the paper states that for arbitrary $n$ (and in particular odd $n$, where $\lambda = n$), the RHS phase factor is $\mathbf{e}[-(\sum_{j=1}^n \mu_j' + \lambda a') \cdot a'']$, specializing at $\mu = 0$ to $\mathbf{e}[-\lambda a' \cdot a'']$. (Note: for even $n$, the author already observes on lines 429–437 that the intermediate un-halved `eqs. (2.25)` and `(2.27)` with $-n a' \cdot a''$ fail at $n = 4, g = 1$ and replaces them by `(Theorem modified)` (`eq. (2.34)`) and `(Corollary modified)` (`eq. (2.35)`), which hold verbatim for all positive even $n$; `unhalved_corollary_false_at_four` and `unhalved_theorem_false_at_four` record the formal $n = 4, g = 1$ verification at $\tau = i, z_j = -(1 + i)/2$.)
  2. In Section 3 (`main.tex` lines 522–583 and 599–653, `eqs. (3.1)`, `(3.4)`, `(3.6)`, `(3.8)`, and `(3.14)`), specializing `(Corollary modified)` (`eq. (2.35)`) to $n = 3$ ($\lambda = 3$) with phase $\mathbf{e}[-3 a' \cdot a'']$ assigns $\omega^2 = \mathbf{e}[-1/3]$ to the $(1/3, 1/3)$ and $(2/3, 2/3)$ terms and $\omega = \mathbf{e}[1/3]$ to the $(1/3, 2/3)$ and $(2/3, 1/3)$ terms, yielding in `eq. (3.14)`
     $$\genfrac{[}{]}{0pt}{}{0}{0}^3 = \genfrac{[}{]}{0pt}{}{0}{1/3}^3 + \genfrac{[}{]}{0pt}{}{1/3}{0}^3 + \omega\genfrac{[}{]}{0pt}{}{1/3}{2/3}^3 + \omega^2\genfrac{[}{]}{0pt}{}{1/3}{1/3}^3.$$
- **Note**: In the step from `eq. (2.21)` to `eq. (2.23)`, substituting the true dual character value $\chi(\eta + \zeta) = \mathbf{e}[\sum_{j=1}^n p_j \cdot a'' + c(n)\lambda\, a' \cdot a'']$ produces the exponent
  $$-\Bigl(\sum_{j=1}^n \mu_j'\Bigr) \cdot a'' + \bigl(c(n)\lambda - n\bigr)\, a' \cdot a''.$$
  For even $n = 2\lambda$, $c(n) = 1$ gives $c(n)\lambda - n = -\lambda$, confirming `(Theorem modified)` (`eq. (2.34)`) and `(Corollary modified)` (`eq. (2.35)`) verbatim. For odd $n$, however, $\lambda = n$ and $c(n) = (n + 1)/2$ give $c(n)\lambda - n = \frac{n(n - 1)}{2}$, which for $n = 3$ is $+3 \equiv -6 \pmod{9}$ rather than $-3 \pmod{9}$. Consequently, in all $n = 3$ identities of Section 3, the coefficients $\omega$ and $\omega^2$ are interchanged: $(1/3, 1/3)$ and $(2/3, 2/3)$ carry $\omega$, while $(1/3, 2/3)$ and $(2/3, 1/3)$ carry $\omega^2$ (matching the $q^{1/3}$-series cancellation $1 + \omega \cdot \omega + \omega^2 \cdot \omega^2 = 1 + \omega^2 + \omega = 0$).
- **Counterexample and formalization**:
  - Genuine-carrier counterexamples at $\tau = 6i$ ($\operatorname{Im}(6i) = 6 > 0$) using $[1/3, 1/3](6i)^3 \neq [1/3, 2/3](6i)^3$ (`thetaConst_one_third_pow_three_ne_two_third` in `ThetaConstants.lean`):
    `sogo_ternary_theta_constants_identity_false`, `sogo_ternary_nine_term_constants_false`, `sogo_ternary_theta_functions_identity_false`, `sogo_ternary_addition_formula_genus_one_false`, `sogo_halved_corollary_modified_false_at_three`, and `sogo_theorem_modified_false_at_three` (`Papers/arxiv_2412_06076/ErrataCounterexamples.lean`).
  - Adjusted formulations:
    - Unified all-$n$ general and zero-characteristic theta relations: `general_theta_relation` and `general_theta_relation_zero_char` (`Papers/arxiv_2412_06076/ThetaRelations.lean`).
    - Verbatim even-$n$ theorem and corollary: `even_general_theta_relation` and `even_zero_char_theta_relation` (`Papers/arxiv_2412_06076/ThetaRelations.lean`).
    - Repaired odd-$n$ theorem and corollary: `odd_general_theta_relation` and `odd_zero_char_theta_relation` (`Papers/arxiv_2412_06076/ThetaRelations.lean`).
    - Repaired $n = 3$ Section 3 addition formulas and theta constants identities: `ternary_addition_formula_arbitrary_genus`, `ternary_addition_formula_genus_one`, `ternary_addition_formula_genus_two`, `ternary_theta_functions_identity`, `ternary_theta_constants_nine_term`, and `ternary_theta_constants_identity` (`Papers/arxiv_2412_06076/AdditionFormulas.lean`).

### 3. Omitted Exponent $2$ in Displayed Series of `eq. (3.9)` (`main.tex` line 611)

- **Compiled statement**: In Section 3.2 (`main.tex` line 611, `eq. (3.9)`), the inline series expansion for the theta constant reads
  $$\genfrac{[}{]}{0pt}{}{\alpha}{\beta} = \vartheta\binom{\alpha}{\beta}(0, \tau) = \sum_{n=-\infty}^\infty \mathbf{e}\!\left[\frac{1}{2}(n + \alpha)\tau + (n + \alpha)\beta\right],$$
  omitting the exponent $2$ on $(n + \alpha)^2$ (which appears immediately in `eqs. (3.10)` and `(3.12)` on lines 616, 618, 630, 633, and 635).
- **Note**: For every $\tau \in \mathbb{C}$ with $\operatorname{Im}\tau > 0$, $\alpha \in \mathbb{C}$, and $\beta \in \mathbb{R}$, the unsquared series $\sum_{n \in \mathbb{Z}} \mathbf{e}[\frac{1}{2}(n + \alpha)\tau + (n + \alpha)\beta]$ fails to converge because its negative-index terms grow exponentially as $e^{\pi |n| \operatorname{Im}\tau}$.
- **Counterexample and formalization**:
  - Divergence proof on the upper half-plane: `eq_3_9_unsquared_not_summable` (`Papers/arxiv_2412_06076/ErrataCounterexamples.lean`).
  - Adjusted formulation: `thetaConst` and `thetaConst_eq_cexpTwoPiI_tsum` (`Papers/arxiv_2412_06076/ThetaConstants.lean`) use the quadratic exponent $\frac{1}{2}(n + \alpha)^2 \tau + (n + \alpha)\beta$.

## Source & Attribution

- **Title**: *Theory of general theta relations, addition formulas, and theta constants identities*
- **Author(s)**: Kiyoshi Sogo
- **Copyright**: Copyright © 2024 Kiyoshi Sogo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06076 (`arXiv:2412.06076v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` carriers (`Matrix.IsSiegelUpperHalf`, `AlgebraicGeometry.riemannTheta`, `AlgebraicGeometry.thetaChar`, `jacobiTheta₂`, `AddSubgroup`, `QuotientAddGroup`, `AddChar`, and `ZMod.stdAddChar`) inside `namespace Papers.arxiv_2412_06076` under standard Lean axioms:

1. **Reflection Matrices, Cycle Numbers, and Canonical Theta Bridges (`Defs.lean`)**:
   - Jacobi's $4 \times 4$ matrix `jacobiMatrixA` and Smith–Sogo's $n \times n$ involutive reflection matrix $S_n = \frac{2}{n}\Lambda - E$ (`reflectionMatrixS`, `smithMatrixS`, and module-valued `reflectionAction`) preserving vector sums, dot products, and genus-$g$ quadratic forms `quadOmega`.
   - Sogo's cycle number $\lambda(n)$ (`cycleNumber`: $n/2$ for even $n$ and $n$ for odd $n$), explicit table values for $n = 3, \dots, 10$, integer-coset halving under $S_n$ (`reflectionAction_int_coset`), even-$n$ symmetric/antisymmetric pair decomposition (`even_pair_avg_reflection`, `even_pair_half_diff_reflection`), and dual-character multiplier `dualCharMultiplier`.
   - Canonical bridges identifying Sogo's genus-$g$ theta series $\vartheta_\mu(z, \tau)$ with `AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)` and Mathlib's `jacobiTheta₂`.
2. **Lattice Tower, Dual Characters, and Igusa's Summation Lemma (`Lattices.lean`)**:
   - The lattice tower $L_1 = \mathbb{Z}^{ng}$, $L_2 = \mathbb{Z}^{ng} S_n$, and $L = L_1 + L_2$ as `AddSubgroup (Fin n → Fin g → ℚ)` subgroups, explicit structure $L = \mathbb{Z}^{ng} + \Delta(\frac{1}{\lambda}\mathbb{Z}^g)$, canonical quotient isomorphisms $L / L_1 \simeq (\mathbb{Z}/\lambda\mathbb{Z})^g$ and $L / L_2 \simeq (\mathbb{Z}/\lambda\mathbb{Z})^g$, relative index formulas $[L : L_1] = [L : L_2] = \lambda^g$, Pontryagin dual parametrization `dualCharEquiv`, and Igusa's summation identity (`igusa_lattice_lemma_abstract`, `igusa_lattice_lemma`).
3. **Genus-1 Elliptic Theta Functions, Theta Constants, and Cubic Symmetries (`ThetaConstants.lean`)**:
   - Genus-$1$ theta functions `ellipticThetaChar`, Jacobi half-characteristic functions `jacobiHalfTheta` with even/odd parity and $\vartheta_{11}(0, \tau) = 0$, theta constants `thetaConst` with reflection symmetries under $\alpha \mapsto 1 - \alpha$ and $\beta \mapsto 1 - \beta$, the primitive cube root $\omega = \mathbf{e}[1/3]$ (`cubeRootOmega`), the four denominator-$3$ cubic theta-constant symmetries, and strict non-equality $[1/3, 1/3](6i)^3 \neq [1/3, 2/3](6i)^3$.
4. **General Theta Relations and Classical Quartic Identities (`ThetaRelations.lean`)**:
   - Unified all-$n$, arbitrary-genus theta relation (`general_theta_relation`, `general_theta_relation_zero_char`) for any period matrix $\tau$ in the Siegel upper half-space $\mathfrak{H}_g$.
   - Verbatim even-$n$ `(Theorem modified)` and `(Corollary modified)` (`even_general_theta_relation`, `even_zero_char_theta_relation`), repaired odd-$n$ general and zero-characteristic theta relations (`odd_general_theta_relation`, `odd_zero_char_theta_relation`), and Section 1 quartic specializations: Smith's theta relation (`smith_quartic_theta_relation`), Jacobi's matrix-$A$ theta relation (`jacobi_quartic_theta_relation_A`), and Jacobi's quartic identity (`jacobi_quartic_theta_identity`).
5. **Ternary Addition Formulas and Theta Constants Identities (`AdditionFormulas.lean`)**:
   - Explicit $n = 3$ coordinate transformation, repaired arbitrary-genus $n = 3$ addition formula, explicit $9$-term genus-$1$ addition formula, $81$-term genus-$2$ addition formula with coefficients in $\{1, \omega, \omega^2\}$, genus-$1$ ternary theta functions identity, $9$-term and $4$-term ternary theta constants identities, Jacobi's quartic theta constants identity, and higher-genus non-vacuity witnesses on $\mathfrak{H}_2$.
6. **Statement Discrepancies and Counterexamples (`ErrataCounterexamples.lean`, `## Formalization Notes`)**:
   - Formal counterexamples on genuine carriers documenting the statement discrepancies in `arXiv:2412.06076v1`, including the non-triviality of literal `eq. (2.17)` on $L_1$, the $n = 4$ failure of the intermediate un-halved `(Theorem)` / `(Corollary)` noted by the author, the odd-$n$ phase-sign swap ($\omega \leftrightarrow \omega^2$) in `(Theorem modified)`, `(Corollary modified)`, and Section 3's $n = 3$ formulas at $\tau = 6i$, and the non-summability of the unsquared typographical display in `eq. (3.9)`.

## Module Map

- `Papers/arxiv_2412_06076.lean` — Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2412_06076/Defs.lean` — Complex exponential $\mathbf{e}[z]$, matrices $A$, $S$, $S_n$, `reflectionAction`, `cycleNumber`, `dualCharMultiplier`, and canonical Riemann/Jacobi theta bridges.
- `Papers/arxiv_2412_06076/Lattices.lean` — Lattice tower $L_1, L_2, L$, quotient equivalences, index formulas $[L : L_1] = [L : L_2] = \lambda^g$, dual characters, and Igusa's summation lemma.
- `Papers/arxiv_2412_06076/ThetaConstants.lean` — `ellipticThetaChar`, `jacobiHalfTheta`, `thetaConst`, reflection and cubic symmetries, `cubeRootOmega`, and upper-half-plane non-vanishing / non-equality witnesses.
- `Papers/arxiv_2412_06076/ThetaRelations.lean` — `igusaPhi`, unified all-$n$ `general_theta_relation`, verbatim even-$n$ `(Theorem modified)` / `(Corollary modified)`, repaired odd-$n$ relations, and Smith/Jacobi quartic identities.
- `Papers/arxiv_2412_06076/AdditionFormulas.lean` — Repaired Section 3 $n = 3$ addition formulas ($g$ arbitrary, $g = 1$, $g = 2$), ternary theta functions and theta constants identities, Jacobi's quartic theta constants identity, and $\mathfrak{H}_2$ non-vacuity witnesses.
- `Papers/arxiv_2412_06076/ErrataCounterexamples.lean` — Genuine-carrier counterexamples accompanying `## Formalization Notes`.
