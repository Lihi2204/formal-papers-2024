# Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality (`arXiv:2407.05212v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
*Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality* (`arXiv:2407.05212v2`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality*
- **Author(s)**: Fritz Gesztesy, Michael M. H. Pang, Jonathan Stanfill
- **Copyright**: Copyright © 2024 Fritz Gesztesy, Michael M. H. Pang, Jonathan Stanfill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05212 (`arXiv:2407.05212v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results in Sections 1 and 2 of `arXiv:2407.05212v2` (before `\end{document}`) are formalized
unconditionally under standard Lean axioms for both real-valued and complex-valued (more generally,
`RCLike`-valued) test functions on Euclidean balls $B_n(0; R) \subset \mathbb{R}^n$ ($n \ge 2$,
$R > 0$), arbitrary weight exponents $\gamma \in \mathbb{R}$, iterated-logarithm depth
$N \in \mathbb{N}$, and scale parameters $\eta \ge e_N R$:

1. **Constants & Spherical Harmonics (`Papers/arxiv_2407_05212/Defs.lean`)**:
   - Eigenvalues $\lambda_j = j(j + n - 2)$ and multiplicities $m(\lambda_j)$ of
     $-\Delta_{\mathbb{S}^{n-1}}$ (`(2.3)`–`(2.4)`).
   - Caldiroli--Musina weighted Rellich constant $C_{n,\gamma}$ (`(1.2)`) and optimal
     Hardy--Rellich constant $A_{n,\gamma} = \min_{j \in \mathbb{N}_0} \alpha_{n,\gamma,\lambda_j}$
     (`(1.4)`–`(1.5)`, `(2.8a)`–`(2.8b)`), together with the unweighted evaluations $A_{n,0}$
     for $n = 2$, $n = 3$, $n = 4$, and $n \ge 5$ (`(1.6)`).
   - Orthonormal spherical harmonic eigenbasis $\{\varphi_{j,\ell}\}$, spherical Fourier modes
     $F_{f,j,\ell}(r)$ (`(2.6)`), Euclidean gradient squared norm $|\nabla f(x)|^2$, and
     spherical gradient squared norm $|\nabla_{\mathbb{S}^{n-1}} f(r,\cdot)(\theta)|^2$.

2. **Bounded-Interval Logarithmic Hardy Inequality (`Papers/arxiv_2407_05212/LogHardy.lean`)**:
   - Exact first-order factorization remainder identity `(2.4)`–`(2.5)` and weighted logarithmic
     Hardy inequality `(2.1a)` (Lemma 2.1) on $(0, R)$ for compactly supported $C^1$ functions and
     smooth test functions $\mathcal{D}((0, R); \mathbb{K})$, plus a strictly positive witness in
     the critical case $\alpha = 1$, $N = 1$.

3. **Polar Gradient & Parseval Decompositions (`Papers/arxiv_2407_05212/SphericalModes.lean`)**:
   - Pointwise polar gradient decomposition `(2.5a)` and weighted radial (`(2.12b)`),
     spherical-gradient (`(2.13b)`), and full-gradient (`(2.4a)`, Lemma 2.2) Parseval identities on
     $B_n(0; R)$.

4. **Laplacian Parseval Expansion (`Papers/arxiv_2407_05212/LaplacianParseval.lean`)**:
   - Single-mode weighted second-order radial integration by parts and the spherical-harmonic
     Parseval identity `(2.9a)` for $\int_{B_n(0; R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x$.

5. **Main Logarithmic Hardy--Rellich Inequality (`Papers/arxiv_2407_05212/LogHardyRellich.lean`)**:
   - Algebraic mode bound `(2.11a)` (`hardyRellichConst_mul_eigen_le`), single-mode logarithmic
     Hardy--Rellich inequality `(2.12a)` (`mode_logHardyRellich_inequality`), the main logarithmic
     Hardy--Rellich inequality `(2.7a)` / `(1.10)` (`logHardyRellich_inequality` and
     `logHardyRellich_inequality_testFunction`), extension to open subsets
     $\Omega \subseteq B_n(0; R)$ (`logHardyRellich_inequality_open_subset`, Remark 2.4(iv)), and
     a strictly positive non-vacuity witness at $n = 2$, $\gamma = 0$, $N = 1$
     (`exists_strict_pos_logHardyRellich_two_zero`).

6. **Sharpness / Optimality of $A_{n,\gamma}$ (`Papers/arxiv_2407_05212/OptimalityRadial.lean`, `Papers/arxiv_2407_05212/Optimality.lean`)**:
   - Construction of compactly supported radial logarithmic scaling profiles on $(0, R)$ and
     single-mode test functions $g_m \in C_0^\infty(B_n(0; R) \setminus \{0\})$.
   - Convergence of the weighted Hardy--Rellich Rayleigh quotient to
     $\alpha_{n,\gamma,\lambda_j}$ (`tendsto_optTestFun_rayleighQuotient`), vanishing of both
     normalized logarithmic remainder ratios (`tendsto_optTestFun_logRemainder_quotients`), and
     optimality of $A_{n,\gamma}$ in `(2.7a)` for all $(n, \gamma)$ with $n \ge 2$ excluding the
     two critical pairs $(n, \gamma) \in \{(2, 2), (3, 1)\}$ (`hardyRellichConst_optimal` and
     `hardyRellichConst_optimal_testFunction`, Theorem 2.3).
