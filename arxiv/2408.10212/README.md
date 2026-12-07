# Uniform Haar Wavelet Solutions for Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All section, theorem, and equation references below refer to the compiled source `LN3.tex` (`arXiv:2408.10212v1`).

### 1. Power-difference inequality in Section 4.1 (Lemma 4.1)

#### Note
Lemma 4.1 (Section 4.1) states that for $r, s > 0$ and $1 < \alpha \le 2$,
$$r^\alpha - s^\alpha \le (r - s)^\alpha.$$
This inequality reverses direction for $\alpha > 1$ whenever $0 < s < r$: writing $f(x) = (1 - x)^\alpha + x^\alpha$ on $[0, 1]$, the proof assumes $\min_{x \in [0, 1]} f(x) = 1$, whereas $f$ is strictly convex on $[0, 1]$ with global minimum $f(1/2) = 2^{1 - \alpha} < 1$ for every $\alpha > 1$.

#### Lean counterexamples and amended statements
In [`Papers/arxiv_2408_10212/ConvergenceSetup.lean`](Papers/arxiv_2408_10212/ConvergenceSetup.lean):
- `Papers.arxiv_2408_10212.lemma4_1_counterexample` proves that $r = 2$, $s = 1$, $\alpha = 2$ satisfy all hypotheses ($0 < s < r$, $1 < \alpha \le 2$) while $2^2 - 1^2 = 3 \not\le 1 = (2 - 1)^2$.
- `Papers.arxiv_2408_10212.lemma4_1_proof_min_counterexample` proves that $(1 - 1/2)^\alpha + (1/2)^\alpha < 1$ for every $\alpha > 1$.
- `Papers.arxiv_2408_10212.sub_rpow_le_rpow_sub_rpow_of_one_le` proves the sharp reversed inequality $(r - s)^\alpha \le r^\alpha - s^\alpha$ for all $\alpha \ge 1$ and $0 \le s \le r$.
- `Papers.arxiv_2408_10212.rpow_sub_rpow_le_sub_rpow_of_le_one` proves that the stated inequality $r^\alpha - s^\alpha \le (r - s)^\alpha$ holds in the concave regime $0 < \alpha \le 1$ and $0 \le s \le r$.

### 2. Convergence theorem in Section 4.1 (Theorem 4.2 and Eq. (38))

#### Note
Theorem 4.2 (Section 4.1, whose concluding bound is numbered Eq. (38) in its proof) states that if $|D^{\alpha + 1} y(x)| \le \varepsilon$ on $[0, 1]$ and $k$ is any positive real number, then
$$\|E_M\|_2 \le k \varepsilon \left(\frac{1}{2^{J + 1}}\right)^{\alpha - 1} \left\{ \left(\frac{1}{2^{J + 1}}\right) \left(\frac{1}{2^\alpha - 1}\right) + \frac{\mathbf{c}}{2\mathbf{d}} \left(\frac{1}{2^{\alpha - 1} - 1}\right) \right\}.$$
Three analytic conditions need modification for a valid theorem on genuine solutions:
1. **Prefactor $k$ cannot be an arbitrary positive real**: Since the right-hand side scales linearly with $k$, for any fixed non-polynomial data with $\|E_M\|_2 > 0$, choosing $k > 0$ sufficiently small violates the inequality. Taking $k \ge 2 / \Gamma(\alpha + 1)$ supplies a valid uniform constant (together with the correct sign and constant factor in the integral bound for $|p_{\alpha, \varrho}(x)|$ when $x \ge \Upsilon_3(\varrho)$, whose derivation in the proof relied on the reversed inequality of Lemma 4.1).
2. **Derivative order mismatch ($\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y$ vs $D^{\alpha + 1} y$)**: Bounding the wavelet coefficients of $g = D^\alpha y$ via the Mean Value Theorem requires $|\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y| \le \varepsilon$ on $(0, 1)$ (with $D^\alpha y$ continuous on $[0, 1]$ and differentiable on $(0, 1)$). Because $\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y(x) = D^{\alpha + 1} y(x) + \frac{x^{1 - \alpha}}{\Gamma(2 - \alpha)} y''(0)$ for $1 < \alpha < 2$ and $y \in C^3([0, 1])$, assuming only $|D^{\alpha + 1} y| \le \varepsilon$ is insufficient unless either $\alpha = 2$ or $y_{[0, 1]}''(0) = 0$: e.g., $y(x) = x^2$ solving a genuine BVP at $(\alpha, \beta) = (3/2, 1/2)$ satisfies $D^{5/2} y \equiv 0$, yet $\|E_1\|_2 > 0$.
3. **Boundary coefficient ratio**: In the triangle inequality step of the proof, the boundary ratio $\mathbf{c} / (2 \mathbf{d})$ must be replaced by its absolute value $|\mathbf{c}| / (2 |\mathbf{d}|)$ with $\mathbf{d} \neq 0$; otherwise $\mathbf{c} / \mathbf{d} < 0$ can make the right-hand side negative (e.g. $\mathbf{c} = -2$, $\mathbf{d} = 1$).

#### Lean counterexamples and amended statements
In [`Papers/arxiv_2408_10212/ConvergenceSetup.lean`](Papers/arxiv_2408_10212/ConvergenceSetup.lean) and [`Papers/arxiv_2408_10212/Convergence.lean`](Papers/arxiv_2408_10212/Convergence.lean):
- `Papers.arxiv_2408_10212.theorem4_2_k_arbitrary_counterexample` constructs the exact solution $y(x) = x^3$ (`P.IsSolution y`) at $(\alpha, \beta) = (2, 1)$ with $f(u) = -9 \max(u, 0)^{1/3}$, $\mathbf{c} = 0$, $\mathbf{d} = 1$, continuous $D^3 y \equiv 6$, $\varepsilon = 6$, and $J = 0$, and exhibits $k > 0$ violating `convBoundPaper`.
- `Papers.arxiv_2408_10212.theorem4_2_order_shift_counterexample` constructs the exact solution $y(x) = x^2$ (`P.IsSolution y`) at $(\alpha, \beta) = (3/2, 1/2)$ with $f(u) = -\frac{4}{\sqrt{\pi}} \max(u, 0)^{1/4} - \frac{8}{3\sqrt{\pi}} \sqrt{\max(u, 0)}$, where $D^{\alpha + 1} y \equiv 0$ is continuous on $[0, 1]$, yet for every $k > 0$ there exists $\varepsilon > 0$ violating `convBoundPaper`.
- `Papers.arxiv_2408_10212.theorem4_2_signed_cd_counterexample` constructs the exact solution $y(x) = x^3$ (`P.IsSolution y`) with $f(u) = -9 \max(u, 0)^{1/3}$, $\mathbf{b} = -5$, $\mathbf{c} = -2$, $\mathbf{d} = 1$, and continuous $D^3 y \equiv 6$, where the signed right-hand side `convBoundPaper` evaluates to $-5/2 < 0 \le \|E_1\|_2$.
- `Papers.arxiv_2408_10212.abs_haarError_le` and `Papers.arxiv_2408_10212.l2Norm01_haarError_le` prove the repaired pointwise and $L^2([0, 1])$ error bounds for every $k \ge 2 / \Gamma(\alpha + 1)$, with $|\mathbf{c}| / (2 |\mathbf{d}|)$ and $|\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y| \le \varepsilon$.
- `Papers.arxiv_2408_10212.l2Norm01_haarError_le_of_contDiff` establishes the $C^3([0, 1])$-compatibility corollary under $|D^{\alpha + 1} y| \le \varepsilon$, $k \ge 2 / \Gamma(\alpha + 1)$, and $\alpha = 2 \lor y_{[0, 1]}''(0) = 0$.
- `Papers.arxiv_2408_10212.tendsto_l2Norm01_haarError` proves $\lim_{J \to \infty} \|E_{2^J}\|_2 = 0$.

### 3. Routine formalization conventions

The following standard tacit hypotheses are made explicit in the formalization without changing the mathematical content: $t \in [0, 1]$ in the Section 2.3 fractional integral formula for $h_1$ and $\nu > -1$, $\gamma + \nu > 0$, $\tau \ge 0$ in Lemma 2.1 ([`Prelim.lean`](Papers/arxiv_2408_10212/Prelim.lean)); $\mathbf{d} \neq 0$ in the Section 3 Haar wavelet representation of $y_{r+1}$ ([`Defs.lean`](Papers/arxiv_2408_10212/Defs.lean), [`Volterra.lean`](Papers/arxiv_2408_10212/Volterra.lean), [`Method.lean`](Papers/arxiv_2408_10212/Method.lean)); positive-denominator/domain guards $0 < E_{\mathrm{next}}$ in `rateOfConvergence` and `BddAbove` for supremum bounds in `residualError` ([`StabilityAndExamples.lean`](Papers/arxiv_2408_10212/StabilityAndExamples.lean)).

## Source & Attribution

- **Title**: *Uniform Haar Wavelet Solutions for Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects*
- **Authors**: Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma
- **Source**: [arXiv:2408.10212](https://arxiv.org/abs/2408.10212) (`arXiv:2408.10212v1`, 2024; source files `LN3.tex`, `LN3.bib`, `LN3.bbl`, and `SOURCE_LICENSE.txt` in the source archive)
- **Copyright**: Copyright © 2024 Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, retained under the Creative Commons license below.
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The underlying preprint is offered as-is and without any representations or warranties of any kind (see Section 5 of CC BY 4.0 in the [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory and [Papers/arxiv_2408_10212.lean](Papers/arxiv_2408_10212/) contain an AI-generated Lean 4 formalization adapted from `arXiv:2408.10212v1`, comprising translated mathematical definitions, theorem statements, proofs, and standalone documentation (`README.md`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, lemmas, algorithm formulations, convergence theorems, stability bounds, and symbolic boundary-value test problems from the compiled LaTeX source `LN3.tex` under standard Lean axioms:

- **Source scope and formalization notes**: The source archive contains `LN3.tex`, `LN3.bib`, `LN3.bbl`, and `SOURCE_LICENSE.txt` (plot/flowchart graphics referenced in the TeX are not present). Two analytical statements in Section 4.1 (Lemma 4.1 and Theorem 4.2, with its concluding bound Eq. (38)) do not hold as written in `arXiv:2408.10212v1`; formal counterexamples and amended theorems are provided in [ConvergenceSetup.lean](Papers/arxiv_2408_10212/ConvergenceSetup.lean) and [Convergence.lean](Papers/arxiv_2408_10212/Convergence.lean) and documented in `## Formalization Notes`.
- **Numerical tables and plots outside the formal proof scope**: Tables 1–14 (computed in Mathematica across varying $(J, \alpha, \beta)$ in Sections 4.2 and 5) and Figures 1–16 report floating-point numerical experiments rather than formal deductive theorems, so we formalize the exact definitions (`condNum`, `IsNumericallyStable`, `residualAt`, `residualError`, `rateOfConvergence`), linear-system stability bounds, symbolic Test Cases 1–3, explicit collocation matrix invertibility and UFHWCM non-vacuity on Test Case 1, the exact Chandrasekhar stellar-structure solution $\theta(t) = (1 + t^2 / 3)^{-1/2}$, and joint non-vacuity witnesses on Test Cases 1 and 2.

## Module Structure

| Source Section | Contents | Lean Module |
|:--- |:--- |:--- |
| §2 (Preliminary), §§2.1–2.3 | Uniform Haar wavelets $h_\varrho$, breakpoints $\Upsilon_1, \Upsilon_2, \Upsilon_3$, integer-order integrals $\mathcal{P}_{v, \varrho}$, collocation grid $\eta_{cl}$, Caputo/Riemann–Liouville lemmas (Lemmas 2.1–2.3), closed-form fractional integrals $p_{\upsilon, \varrho}$, matrices $H$ and $P_\upsilon$ | [`Prelim.lean`](Papers/arxiv_2408_10212/Prelim.lean) |
| §1 (classical & fractional Lane–Emden BVPs), §3 (quasilinearization & Haar ansatz) | Classical & fractional regular $\beta$-singular Lane–Emden BVPs (`BetaSingularBVP`), quasilinearization (`IsQuasilinearizedAt`), uniform Haar ansatz (`haarApproxSol`), boundary condition satisfaction, first derivatives, and exact Caputo derivative at $\beta \in (0, 1]$ | [`Defs.lean`](Papers/arxiv_2408_10212/Defs.lean) |
| §3 (Volterra–Haar integral representation) | Exact $\alpha$-order Caputo derivative away from dyadic jump points and at collocation points, plus the Volterra–Haar representation theorem (`eq_haarApproxSol_of_caputoDerivCeil_eq`) | [`Volterra.lean`](Papers/arxiv_2408_10212/Volterra.lean) |
| §3 (Proposed Method & Its Algorithm, Steps 1–6) | Volterra $AC^2$ non-vacuity witness (`haarApproxSol_eq_taylor`), $2M \times 2M$ collocation system $T V = B$ (`collocationMatrix`, `collocationRHS`, `mulVec_collocationMatrix_eq_collocationRHS_iff`), and UFHWCM iteration (`ufhwcmStep`, `ufhwcmIter`, `ufhwcmStep_isQuasilinearizedAt`) | [`Method.lean`](Papers/arxiv_2408_10212/Method.lean) |
| §4.1 (Lemma 4.1, Theorem 4.2, Eq. (38)) | Counterexamples and adjusted formulations for the power-difference inequality, exact Haar coefficients and $L^2([0, 1])$ error definitions, and Theorem 4.2 counterexamples | [`ConvergenceSetup.lean`](Papers/arxiv_2408_10212/ConvergenceSetup.lean) |
| §4.1 (Theorem 4.2, Eq. (38)) | Repaired pointwise and $L^2([0, 1])$ error bounds, $C^3$-compatibility corollary, and asymptotic convergence $\lim_{J \to \infty} \|E_{2^J}\|_2 = 0$ | [`Convergence.lean`](Papers/arxiv_2408_10212/Convergence.lean) |
| §4.2 (Theorem 4.3), §5 (Numerical Illustration, Test Cases 1–3), §1 (Chandrasekhar BVP) | Euclidean $L^2$-operator condition number $\kappa(T)$, LeVeque numerical stability `IsNumericallyStable` and perturbation bounds, residual error $E_{\mathrm{res}}$, empirical convergence rate $\mathrm{RoC}$, Test Cases 1–3 instantiations, collocation matrix invertibility witness, exact Chandrasekhar solution, and joint non-vacuity witnesses | [`StabilityAndExamples.lean`](Papers/arxiv_2408_10212/StabilityAndExamples.lean) |
| Root umbrella | Re-exports all seven submodules | [`../arxiv_2408_10212.lean`](Papers/arxiv_2408_10212/) |

## Verification

The modules compile without `sorry` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven assumptions.
