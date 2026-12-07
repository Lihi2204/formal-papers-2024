# Comments on Finite Termination of the Generalized Newton Method for Absolute Value Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chun-Hua Guo, *Comments on finite termination of the generalized Newton method for absolute value equations* (`arXiv:2401.12407v1`).

## Formalization Notes

Chun-Hua Guo, *Comments on finite termination of the generalized Newton method for absolute value equations*, `arXiv:2401.12407v1` (https://arxiv.org/abs/2401.12407).

None.

## Source & Attribution

- **Title**: *Comments on finite termination of the generalized Newton method for absolute value equations*
- **Author(s)**: Chun-Hua Guo
- **Copyright**: Copyright © 2024 Chun-Hua Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12407 (`arXiv:2401.12407v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, corollaries, theorems, remarks, and concrete examples in Sections 1–5 of `arXiv:2401.12407v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses.

All paper-specific declarations are placed in `namespace Papers.arxiv_2401_12407` over finite coordinate spaces `ι → ℝ` and real square matrices `Matrix ι ι ℝ`:

1. **Absolute value equations and generalized Newton iteration**: the absolute value equation $Ax - |x| = b$ (`IsAVESolution`), the componentwise sign vector and diagonal generalized Jacobian $D(x) = \mathrm{diag}(\mathrm{sign}(x))$ (`signVec`, `diagSign`), the generalized Newton step $x^{i+1} = (A - D(x^i))^{-1}b$ (`gnmStep`, `gnmSeq`, `IsGNMDefinedUpTo`, `IsGNMWellDefined`), regular interval matrices $[A - I, A + I]$ (`IsRegularInterval`), Perron–Frobenius and $M$-matrix preliminaries (Lemmas 1–5), and the spectral-radius formula $\rho((I - X)^{-1} X) = \rho(X)/(1 - \rho(X))$ for $X \ge 0$ with $\rho(X) < 1$ (Lemma 6).
2. **Finite termination and global convergence**: sign-stabilization termination criteria (Propositions 7 and 8), the $2 \times 2$ one-step termination example with $D(x^1) \ne D(x^0)$ (Example 1), automatic finite termination of every convergent generalized Newton trajectory regardless of solution uniqueness (Corollary 9), global linear convergence in the Euclidean norm when $\|A^{-1}\| < 1/3$ (Theorem 10), global convergence and finite termination when $\rho(|A^{-1}|) < 1/3$ (Theorem 11), the $n \times n$ unit upper-triangular family separating $\|A^{-1}\| > 2^{n-2}$ from $\rho(|A^{-1}|) = 1$ (Example 2), and a non-diagonal $3 \times 3$ witness satisfying both $< 1/3$ regimes.
3. **AVEs associated with $M$-matrices**: equivalence between Assumption `(A2)` and block-irreducible singular $M$-matrix structure of $A - I$ (Proposition 12), iterate monotonicity $x^k \le x^{k+1}$ and $D(x^k) \le D(x^{k+1})$ for $k \ge 1$ together with sharp termination bounds $n + 2$ under nonsingular $M$-matrix $A - I$ and $n + 1$ under irreducible singular $M$-matrix $A - I$ with $v^T b < 0$ and $D(x^0) \ne I$ (Theorem 13), Remark 2 step-$0$ non-monotonicity and the $2 \times 2$ four-step example, the complete solvability trichotomy in the sign of $v^T b$ (unique solution for $v^T b < 0$, no solution for $v^T b > 0$, infinitely many nonnegative solutions for $v^T b = 0$ in Proposition 14), uniqueness of the boundary solution having at least one zero component and $n + 1$-step convergence of generalized Newton iteration to it when $v^T b = 0$ (Theorem 15), the nullvector-free multiple-solution characterization (Section 5), and non-symmetric $3 \times 3$ witnesses.

## Section-to-Module Mapping

| Paper section | Module | Main formalized items |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2401_12407.lean` | Re-exports `Preliminaries`, `Convergence`, and `MMatrixAVE` |
| Sections 1–2 | `Papers/arxiv_2401_12407/Preliminaries.lean` | Eqs. (1)–(3), regular interval matrices `[A - I, A + I]`, Lemmas 1–6 |
| Section 3 | `Papers/arxiv_2401_12407/Convergence.lean` | Propositions 7–8, Example 1, Corollary 9, Theorems 10–11, Example 2, `Fin 3` witness |
| Sections 4–5 | `Papers/arxiv_2401_12407/MMatrixAVE.lean` | Assumptions `(A1)`–`(A2)`, Proposition 12, Theorem 13, Remark 2, Proposition 14, Theorem 15, Section 5 corollary, `Fin 3` witnesses |
| Formalization Notes | `## Formalization Notes` | `None.` |
