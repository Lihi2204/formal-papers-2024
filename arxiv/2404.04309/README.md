# Formalization of `arXiv:2404.04309`

Lean 4 formalization of Vasile Berinde, *"An inertial self-adaptive algorithm for solving split feasibility problems and fixed point problems in the class of demicontractive mappings"* (`arXiv:2404.04309v1`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv-2404.04309.lean`](Papers/arxiv_2404_04309/): Root umbrella re-exporting all formalization modules.
- [`Papers/arxiv-2404.04309/Defs.lean`](Papers/arxiv_2404_04309/Defs.lean): Split feasibility solution set $\mathrm{SFP}(C, Q)$, proximity objective $f(x) = \frac{1}{2}\|(I - P_Q) A x\|^2$, gradient $\nabla f(x) = A^*(I - P_Q) A x$, mapping classes (nonexpansive, quasi-nonexpansive, $k$-strictly pseudocontractive, $k$-demicontractive, demiclosed at $0$), and Algorithm 1 (`hybridInertialSeq`, `inertialTheta`, `inertialExtrapolate`, `adaptiveStepsize`, `hybridInertialStepY`, `hybridInertialAuxV`).
- [`Papers/arxiv-2404.04309/Preliminaries.lean`](Papers/arxiv_2404_04309/Preliminaries.lean): Mapping class hierarchy, Lemma 5 (quasi-nonexpansiveness of Krasnoselskii averages $S_\lambda = (1 - \lambda)I + \lambda S$ for $\lambda \in (0, 1 - k)$), demiclosedness transfer and closedness/convexity of $C \cap \mathrm{Fix}(S)$, Lemma 1 (Hilbert-space squared-norm identities), Lemma 2 and Remark 2.1 (metric projection characterization, firm nonexpansiveness, $1$-inverse strong monotonicity), Lemma 3 ($\|A\|^2$-Lipschitz continuity of $\nabla f$), Fréchet differentiability of $f$, the descent inequality $\langle \nabla f(u), u - x^*\rangle \ge 2 f(u)$ (Eq. (21)), and Lemma 4 (He–Yang two-inequality real-sequence convergence lemma).
- [`Papers/arxiv-2404.04309/Boundedness.lean`](Papers/arxiv_2404_04309/Boundedness.lean): Per-step squared-norm and norm descent estimates Eq. (22), Eq. (23), Eq. (26), Eq. (27), Eq. (43), and Lemma 6 (`bounded_norm_sub_of_hybridInertialSeq`, boundedness of $\{\|x_n - x^*\|\}$).
- [`Papers/arxiv-2404.04309/Convergence.lean`](Papers/arxiv_2404_04309/Convergence.lean): Lemma 7 (`limsup_hybridInertialLambda_le_zero`, subsequence limit implication via weak sequential compactness in Hilbert spaces and demiclosedness of $I - S_\lambda$ at $0$), existence and uniqueness of the variational inequality solution (`existsUnique_variationalInequality_sfp_fixedPoints`), and Theorem 1 (`tendsto_hybridInertialSeq_of_isDemicontractiveMap`, strong convergence of Algorithm 1 to the unique solution $x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$ of $\langle x - x^*, g(x^*) - x^*\rangle \le 0$).
- [`Papers/arxiv-2404.04309/Examples.lean`](Papers/arxiv_2404_04309/Examples.lean): Section 2 Example 1 (`example1Map` on $[0, 1]$), Section 3 Example 2 (`example2_tendsto_seven_eighths` applying Theorem 1 to `example1Map`), Section 4 Example 3 ($5 \times 5$ matrix system on $\mathbb{R}^5$), and verified counterexamples for the six formalization notes documented in `## Formalization Notes`.

## Scope

All definitions, lemmas, propositions, theorems, and examples in Sections 1–4 of `arXiv:2404.04309v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical Hilbert-space, weak-topology, Krasnoselskii averaging, demiclosedness, and metric-projection infrastructure in `Mathlib`, `TauCeti`, and `PaperLib`. Section 4 empirical runtime tables and convergence plots (Table 1 and Figure 1) are numerical experiments outside theorem statements; the algebraic data of Example 3 and the exact fixed/solution vector $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$ are formalized in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).

## Formalization Notes

The notes below record typographical slips in the compiled LaTeX source (`main.tex`, `arXiv:2404.04309v1`) whose literal statements fail under the paper's standing assumptions, together with verified counterexamples in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean) and the intended mathematical statements formalized in [`Defs.lean`](Papers/arxiv_2404_04309/Defs.lean), [`Preliminaries.lean`](Papers/arxiv_2404_04309/Preliminaries.lean), and [`Convergence.lean`](Papers/arxiv_2404_04309/Convergence.lean).

1. **Lemma 2(iii) (`main.tex`, line 240)**:
   - **Compiled statement**: $\langle x - y, P_C x - P_C y \rangle \le \|x - P_C x\|^2 \ge \|P_C x - P_C y\|^2$ for all $y \in C$.
   - **Counterexample**: Take $H = \mathbb{R}$, $C = [0, 1]$, $x = 1 \in C$, and $y = 0 \in C$. Then $P_C x = 1$ and $P_C y = 0$, so $\langle x - y, P_C x - P_C y \rangle = 1$ whereas $\|x - P_C x\|^2 = 0$, yielding $1 \le 0$. Verified in `lemma2_iii_literal_counterexample` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).
   - **Intended statement & repair**: As stated immediately afterward in Remark 2.1 (`main.tex`, line 248), the intended property is $1$-inverse strong monotonicity of $P_C$, namely $\|P_C x - P_C y\|^2 \le \langle x - y, P_C x - P_C y \rangle$ for all $x, y \in H$, formalized in `norm_hilbertProjection_sub_sq_le_inner_sub` in [`Preliminaries.lean`](Papers/arxiv_2404_04309/Preliminaries.lean).

2. **Algorithm 1 iterate formula Eq. (18) (`main.tex`, line 301)**:
   - **Compiled statement**: $y_n := P_C\left((1 - \delta_n) u_n - \tau_n A^*(I - P_Q) A u_n\right) + \delta_n S_\lambda u_n$.
   - **Counterexample**: Take $H_1 = H_2 = \mathbb{R}$, $C = [0, 1]$, $Q = \{0\}$, $A = \mathrm{id}$, $S(x) = -3x$ (which has fixed point $0$ and is $(1/2)$-demicontractive on $\mathbb{R}$), $\lambda = 1/2$, $\delta_n = 1/2$, $\tau_n = 1/2$, and $u_n = 1$. Then the literal formula gives $P_{[0, 1]}(1/2 - 1/2) + (1/2)(-1) = -1/2 \notin C$. Verified in `algorithm1_3_1_literal_counterexample` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).
   - **Intended statement & repair**: Throughout the proofs of Lemma 6 and Lemma 7 (`main.tex`, lines 341, 347, 353, 362, 371, 388, 397, 432, 441, 529, 570, 574), $P_C$ encloses the entire convex combination:
     $$y_n := P_C\left((1 - \delta_n)(u_n - \tau_n A^*(I - P_Q) A u_n) + \delta_n S_\lambda u_n\right),$$
     which guarantees $y_n \in C$ (`hybridInertialStepY_mem` in [`Defs.lean`](Papers/arxiv_2404_04309/Defs.lean)) and yields Eq. (22) (`norm_hybridInertialStepY_sub_sq_le` in [`Boundedness.lean`](Papers/arxiv_2404_04309/Boundedness.lean)).

3. **Algorithm 1 adaptive stepsize $\tau_n$ (`main.tex`, line 314)**:
   - **Compiled statement**: $\tau_n = \frac{\rho_n f(x_n)}{\|f(u_n)\|^2}$.
   - **Counterexample**: Take $H_1 = H_2 = \mathbb{R}$, $Q = \{0\}$, $A = \mathrm{id}$, $x_n = 1$, and $u_n = 0$. Then $f(x_n) = 1/2 > 0$ while $f(u_n) = 0$, so the denominator $\|f(u_n)\|^2 = 0$ vanishes even though $f(x_n) \ne 0$. Verified in `algorithm1_stepsize_literal_counterexample` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).
   - **Intended statement & repair**: Throughout the convergence analysis (`main.tex`, lines 391, 426, 435, 523, 544, 561, 751, 763, 776, 799) and matching the Step 3 stopping criterion $\nabla f(u_n) = 0$ (`main.tex`, line 326), the stepsize is $\tau_n = \frac{\rho_n f(u_n)}{\|\nabla f(u_n)\|^2}$ (with $\tau_n = 0$ when $\nabla f(u_n) = 0$), formalized in `adaptiveStepsize` in [`Defs.lean`](Papers/arxiv_2404_04309/Defs.lean).

4. **Asymptotic bounds on $\{\rho_n\}$ in Lemma 7 and Theorem 1 (`main.tex`, lines 314, 511, and 641)**:
   - **Compiled statement**: Algorithm 1 (`main.tex`, line 314) requires only $\rho_n \in (0, 4)$, and Lemma 7 (`main.tex`, line 511) and Theorem 1 (`main.tex`, line 641) omit $0 < \liminf_{n\to\infty} \rho_n \le \limsup_{n\to\infty} \rho_n < 4$, while inferring $\lim_{k\to\infty} \|\nabla f(u_{n_k})\| = 0$ from $\rho_{n_k}(4 - \rho_{n_k}) f(u_{n_k})^2 / \|\nabla f(u_{n_k})\|^2 \to 0$ (`main.tex`, lines 544–549).
   - **Counterexample**: Take $H_1 = H_2 = \mathbb{R}$, $C = \mathbb{R}$, $Q = \{1\}$, $A = \mathrm{id}$, $S = \mathrm{id}$, $g(x) = \frac{1}{2}x$, $x_0 = x_1 = 0$, $\theta = 0$, $\lambda = 1/2$, $\varepsilon_n = 0$, $\alpha_n = \frac{1}{n+2}$, $\beta_n = \frac{1}{2}$, $\gamma_n = \frac{1}{2} - \frac{1}{n+2}$, $\delta_n = \frac{1}{2}$, and $\rho_n = \frac{1}{(n+2)^2} \in (0, 4)$. Then $\mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) = \{1\}$, yet $0 \le x_n \le 1/8$ for all $n$, so $x_n \not\to 1$. Verified in `algorithm1_rho_liminf_zero_counterexample` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).
   - **Intended statement & repair**: Assume $0 < \liminf_{n\to\infty} \rho_n \le \limsup_{n\to\infty} \rho_n < 4$ (`hρ_inf`, `hρ_sup`) in `limsup_hybridInertialLambda_le_zero` and `tendsto_hybridInertialSeq_of_isDemicontractiveMap` in [`Convergence.lean`](Papers/arxiv_2404_04309/Convergence.lean).

5. **Variational inequality hypothesis Eq. (12) on $x^*$ in Lemma 7 (`main.tex`, lines 511 and 632)**:
   - **Compiled statement**: Lemma 7 (`main.tex`, line 511) states only $x^* \in \mathrm{Fix}(T) \cap \mathrm{SFP}(C, Q)$, while its proof (`main.tex`, line 632) invokes the variational inequality Eq. (12), $\langle g(x^*) - x^*, x - x^*\rangle \le 0$ for all $x \in \mathrm{Fix}(T) \cap \mathrm{SFP}(C, Q)$.
   - **Counterexample**: Take $H_1 = H_2 = \mathbb{R}$, $C = Q = [0, 1]$, $A = \mathrm{id}$, $S = \mathrm{id}$, $g(x) = 0$, $x_0 = x_1 = 0$, $\theta = 0$, $\lambda = 1/2$, $\varepsilon_n = 0$, $\rho_n = 2$, $\alpha_n = \frac{1}{n+2}$, $\beta_n = \frac{1}{2}$, $\gamma_n = \frac{1}{2} - \frac{1}{n+2}$, $\delta_n = \frac{1}{2}$, and $x^* = 1 \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) = [0, 1]$. Then $x_n = u_n = y_n = v_n = 0$ for all $n$, so $\Psi_n = 0 \to 0$ while $\Lambda_n = 2\alpha_n + 1 \ge 1 > 0$. Verified in `lemma7_without_vi_counterexample` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).
   - **Intended statement & repair**: Include the variational inequality hypothesis Eq. (12) (`hvi`) on $x^*$ in `limsup_hybridInertialLambda_le_zero` in [`Convergence.lean`](Papers/arxiv_2404_04309/Convergence.lean).

6. **Example 3 right-hand side entry $b_3$ (`main.tex`, lines 866 and 883)**:
   - **Compiled statement**: $b = (43/16, 2, 19/16, 51/8, 41/8)^T$ for $A x = b$ with solution $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$.
   - **Counterexample**: With row 3 of $A$ given by $(1, 1, 0, 4, 1)$ (`main.tex`, line 858) and $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$, the third coordinate of $A x^*$ is $1/16 + 1/8 + 0 + 2 + 1 = 51/16 \ne 19/16$. Verified in `example3_opA_apply` in [`Examples.lean`](Papers/arxiv_2404_04309/Examples.lean).

7. **Averaging parameter $\lambda \in (0, 1 - k)$ vs. $(0, 1)$ in Algorithm 1 and Theorem 1 (`main.tex`, lines 307 and 641)**:
   - **Compiled statement**: Algorithm 1 specifies $\lambda \in (0, 1)$, and Lemma 6 and Theorem 1 do not restrict $\lambda$ to $(0, 1 - k)$ in their statements.
   - **Intended statement & adjustment**: As required by Lemma 5 (`main.tex`, line 274) and invoked in the proof of Lemma 6 (`main.tex`, line 330), quasi-nonexpansiveness of $S_\lambda = (1 - \lambda)I + \lambda S$ holds for $\lambda \in (0, 1 - k)$. We assume `hlam : lam ∈ Set.Ioo 0 (1 - k)` in `bounded_norm_sub_of_hybridInertialSeq`, `limsup_hybridInertialLambda_le_zero`, and `tendsto_hybridInertialSeq_of_isDemicontractiveMap`.

8. **Hypothesis $x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$ in Lemma 6 (`main.tex`, line 329)**:
   - **Compiled statement**: The statement of Lemma 6 writes only $x^* \in \mathrm{Fix}(S)$.
   - **Intended statement & adjustment**: The proof of Lemma 6 (`main.tex`, line 333) immediately restricts to $x^* \in \mathrm{Fix}(T) \cap \mathrm{SFP}(C, Q)$ (where $T = S_\lambda$, so $\mathrm{Fix}(T) = \mathrm{Fix}(S)$) and uses $x^* \in C$ and $A x^* \in Q$ in Eq. (20)–(22). We state `hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A` in `bounded_norm_sub_of_hybridInertialSeq` and its supporting bounds in [`Boundedness.lean`](Papers/arxiv_2404_04309/Boundedness.lean).

9. **Notation and index adjustments in Lemma 7 (`main.tex`, lines 515–525)**:
   - **Compiled statement**: In the definition of $\Lambda_n$, the fourth term is written $\frac{2\varepsilon_n}{\alpha_n}\|v_n - x^*\|$, and in $\Psi_n$ the factor is written $(4 - \rho)$ without subscript $n$.
   - **Intended statement & adjustment**: Matching the bound $\|v_n - x^*\|^2 \le \|x_n - x^*\|^2 + 2\varepsilon_n\|u_n - x^*\|$ (Eq. (45)) and the derivation of Eq. (46) in Theorem 1, `hybridInertialLambda` uses `‖u n - xStar‖` in the $\frac{2\varepsilon_n}{\alpha_n}$ term; matching Eq. (22) and the proof of Lemma 7 (`main.tex`, line 535), `hybridInertialPsi` uses `4 - ρ n`. In addition, the formalization uses $S$ consistently for the $k$-demicontractive mapping and $T = S_\lambda$ for its Krasnoselskii average, resolving the $S$/$T$ notation swap between Lemma 7 (`main.tex`, line 511) and Theorem 1 (`main.tex`, lines 641 and 747).

## Source & Attribution

- **Title**: *An inertial self-adaptive algorithm for solving split feasibility problems and fixed point problems in the class of demicontractive mappings*
- **Author**: Vasile Berinde
- **Identifier**: `arXiv:2404.04309v1` (<https://arxiv.org/abs/2404.04309>)
- **Original Copyright**: Copyright © 2024 Vasile Berinde
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0, the original work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications**: AI-generated Lean 4 formalization and documentation adapted from the LaTeX source of `arXiv:2404.04309v1`, translating all mathematical definitions, statements, and proofs into machine-checked Lean 4 code and documenting typographical errata in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this formalization by Vasile Berinde or any affiliated institution is implied.
