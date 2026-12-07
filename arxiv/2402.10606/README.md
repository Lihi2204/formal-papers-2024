# On the spectrum of $2\times 2$ Dirac operator with degenerate boundary conditions (`arXiv:2402.10606`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Makin's paper *"On the spectrum of $2\times 2$ Dirac operator with degenerate boundary conditions"* (`arXiv:2402.10606`, `main.tex`).

## Scope

All definitions, intermediate steps, **Theorem 1**, **Remark 1**, **Remark 2**, non-vacuity witnesses, and the formalization note counterexample + repair are formalized completely and unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Description |
|:--- |:--- |
| [`Papers/arxiv_2402_10606.lean`](Papers/arxiv_2402_10606/) | Root export module re-exporting all four submodules. |
| [`Papers/arxiv_2402_10606/Operator.lean`](Papers/arxiv_2402_10606/Operator.lean) | Ambient Hilbert space $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$, $W_1^1[0, \pi]$ regularity (`IsW11OnIcc`, bridged to `TauCeti.HasWeakLineDerivOn`), coefficients $B$ and $V(x)$ `(1)`, boundary functionals $U_1, U_2$ `(2)`, minors $J_{jk}$, invariants $J_0, J_1, J_2$, degenerate boundary conditions, and unbounded operator $\mathbb{L}$ / $\mathbb{L}_0$ `(3)` as `LinearPMap`. |
| [`Papers/arxiv_2402_10606/FundamentalMatrix.lean`](Papers/arxiv_2402_10606/FundamentalMatrix.lean) | Carathéodory existence and uniqueness for $B\mathbf{y}' + V\mathbf{y} = \lambda \mathbf{y}$ with $p, q \in L_1(0, \pi)$, fundamental matrices $E(x, \lambda)$ `(7)` (anchored at $\pi/2$) and $\tilde{E}(x, \lambda)$ (anchored at $0$), Wronskian identity $\det E(x, \lambda) = 1$ `(8)`, and inhomogeneous variation-of-constants primitives. |
| [`Papers/arxiv_2402_10606/CharacteristicSpectrum.lean`](Papers/arxiv_2402_10606/CharacteristicSpectrum.lean) | Characteristic determinants $\Delta(\lambda)$ and $\tilde{\Delta}(\lambda)$, anchor invariance $\tilde{\Delta}(\lambda) = \Delta(\lambda)$, explicit Green's-function resolvent $(\lambda I - \mathbb{L})^{-1}$ for $\Delta(\lambda) \neq 0$, and spectral equivalence $\lambda \in \sigma(\mathbb{L}) \iff \Delta(\lambda) = 0$. |
| [`Papers/arxiv_2402_10606/MainResults.lean`](Papers/arxiv_2402_10606/MainResults.lean) | Reflection symmetry of $E(x, \lambda)$ under `(5)`, boundary identities `(13)`, determinant reduction $\Delta(\lambda) = J_{12} + J_{34}$ under `(4)`, **Theorem 1**, **Remark 1**, **Remark 2**, non-vacuity witnesses, and the formalization note counterexample + repair. |

## Paper-to-Lean Correspondence

| Paper Reference | Mathematical Content | Lean Declaration (`Papers.arxiv_2402_10606`) |
|:--- |:--- |:--- |
| `(1)`, `(2)`, `(3)` | Dirac operator $\mathbb{L}\mathbf{y} = B\mathbf{y}' + V\mathbf{y}$ on $L_2(0, \pi) \oplus L_2(0, \pi)$, two-point boundary conditions $U_j(\mathbf{y}) = 0$, unperturbed operator $\mathbb{L}_0$ | `DiracHilbert`, `diracB`, `diracV`, `boundaryForm`, `IsW11OnIcc`, `diracOp`, `unperturbedDiracOp` |
| Section 1 (`main.tex:119-133`) | Boundary minors $J_{jk}$, invariants $J_0, J_1, J_2$, degenerate boundary condition classification | `boundaryMinor`, `boundaryJ0`, `boundaryJ1`, `boundaryJ2`, `IsDegenerateBC`, `isDegenerateBC_of_minor_cond` |
| `(4)`, `(5)` | Minor condition $J_{14} = J_{23} = J_{13} + J_{24} = 0$ and potential symmetry $p(\pi - x) = -p(x)$, $q(\pi - x) = q(x)$ | `IsSatisfyingCond4`, `IsSymmetricPotential` |
| `(6)`, `(7)`, `(8)` | Scalar Dirac system, fundamental matrix $E(x, \lambda)$ with $E(\pi/2, \lambda) = I$, and $\det E(x, \lambda) = 1$ | `diracFundMatrix`, `diracFundMatrix_half_pi`, `det_diracFundMatrix` |
| `(9)–(13)` (corrected) | Reflection symmetry $e_{11}(\pi - t, \lambda) = e_{22}(t, \lambda)$, $e_{21}(\pi - t, \lambda) = e_{12}(t, \lambda)$ and boundary identities at $0, \pi$ | `diracFundMatrix_reflect`, `diracFundMatrix_boundary_reflect` |
| `main.tex:244-308` | Characteristic determinant $\Delta(\lambda) = 0 \iff \lambda \in \sigma(\mathbb{L})$ and reduction $\Delta(\lambda) = J_{12} + J_{34}$ | `charDet`, `mem_spectrum_iff_charDet_eq_zero`, `charDet_eq_J0_of_cond4` |
| **Theorem 1** (`main.tex:152-160`) | $\sigma(\mathbb{L}) = \sigma(\mathbb{L}_0)$ under `(4)` and `(5)` | `spectrum_diracOp_eq_unperturbed` |
| **Remark 1** (`main.tex:315-330`), `(14)` | Boundary matrices `(14)`, $J_{12} + J_{34} = 1 - b^2$, empty vs. full-plane spectrum, and Cauchy problem at $b = 0$ | `remark1MatA`, `remark1MatB`, `spectrum_remark1MatA_of_sq_ne_one`, `spectrum_remark1MatA_of_sq_eq_one`, `spectrum_cauchyBC_eq_empty` |
| **Remark 2** (`main.tex:331-357`), `(15)` | Matrix $\tilde{A}$, $\tilde{E}(0, \lambda) = I$, $\tilde{\Delta}(\lambda) = s_1(\pi, \lambda) - s_2(\pi, \lambda) \equiv 0$, and $s_1(\pi, \lambda) = s_2(\pi, \lambda)$ | `remark2Mat`, `diracFundMatrixZero`, `charDetZero_remark2Mat`, `remark2Mat_spectrum_and_s1_eq_s2` |

## Formalization Notes

1. **Column identification in the reflection symmetry of the fundamental matrix (`main.tex`, Section 2, lines 229 and 231)**:
   - **Compiled claim**: After substituting $x = \pi - t$ into `(9)` and applying the potential symmetry $p(\pi - t) = -p(t)$, $q(\pi - t) = q(t)$ (`(5)`), the text sets $z_1(t, \lambda) = e_{21}(\pi - t, \lambda)$ and $z_2(t, \lambda) = e_{11}(\pi - t, \lambda)$, derives system `(12)` ($z_2' + p(t) z_1 + q(t) z_2 = \lambda z_1$, $-z_1' + q(t) z_1 - p(t) z_2 = \lambda z_2$), and notes $z_2(\pi/2, \lambda) = 1$, $z_1(\pi/2, \lambda) = 0$. On lines 229 and 231, it then states $z_2(t, \lambda) = e_{22}(t, \lambda)$, $z_1(t, \lambda) = e_{21}(t, \lambda)$, and $e_{21}(t, \lambda) = e_{21}(\pi - t, \lambda)$.
   - **Mathematical correction**: System `(12)` holds identically because `(10)`–`(11)` already incorporate the chain-rule minus sign from differentiating $e_{jk}(\pi - t, \lambda)$ with respect to $t$. However, the initial value $(z_1(\pi/2, \lambda), z_2(\pi/2, \lambda)) = (0, 1)$ matches the second column $(e_{12}(t, \lambda), e_{22}(t, \lambda))$ of $E(t, \lambda)$ rather than $(e_{21}(t, \lambda), e_{22}(t, \lambda))$ (the first column satisfies $(e_{11}(\pi/2, \lambda), e_{21}(\pi/2, \lambda)) = (1, 0)$). By uniqueness for the Cauchy problem `(6)`, $z_1(t, \lambda) = e_{12}(t, \lambda)$ and $z_2(t, \lambda) = e_{22}(t, \lambda)$.
   - **Counterexample on the source domain**: Take the symmetric potential $p(x) \equiv 0$, $q(x) \equiv 0$ on $[0, \pi]$ (satisfying `(5)`), $\lambda = 1$, and $t = 0 \in [0, \pi]$. The fundamental matrix normalized at $\pi/2$ has first column $e_{11}(x, 1) = \cos(x - \pi/2)$ and $e_{21}(x, 1) = \sin(x - \pi/2)$, so $e_{21}(0, 1) = -1 \neq 1 = e_{21}(\pi - 0, 1)$. Formalized in `Papers.arxiv_2402_10606.erratum_false_reflection_counterexample` (`Papers/arxiv_2402_10606/MainResults.lean`).
   - **Formalization**: For all $t \in [0, \pi]$ and $\lambda \in \mathbb{C}$,
     $$e_{11}(\pi - t, \lambda) = e_{22}(t, \lambda), \qquad e_{21}(\pi - t, \lambda) = e_{12}(t, \lambda), \qquad e_{12}(\pi - t, \lambda) = e_{21}(t, \lambda), \qquad e_{22}(\pi - t, \lambda) = e_{11}(t, \lambda).$$
     Evaluating at $t = 0$ yields the exact boundary relations `(13)` ($e_{21}(\pi) = e_{12}(0)$, $e_{12}(\pi) = e_{21}(0)$, $e_{11}(\pi) = e_{22}(0)$, $e_{22}(\pi) = e_{11}(0)$), so `(13)` and **Theorem 1** hold unchanged. Formalized in `Papers.arxiv_2402_10606.diracFundMatrix_reflect` and `Papers.arxiv_2402_10606.diracFundMatrix_boundary_reflect` (`Papers/arxiv_2402_10606/MainResults.lean`).

## Source & Attribution

- **Title**: *On the spectrum of $2\times 2$ Dirac operator with degenerate boundary conditions*
- **Author(s)**: Alexander Makin
- **Copyright**: Copyright © 2024 Alexander Makin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10606 (`arXiv:2402.10606v1`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
