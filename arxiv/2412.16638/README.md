# Mixed-Precision Runge--Kutta Methods for Partial Differential Equations (`arXiv:2412.16638v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, perturbation and stability analyses,
three-dimensional fast-diagonalization preconditioner identities, tensor-product kernel sweeps,
and analytical PDE test cases from Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina
Kormann, *Performance evaluation of mixed-precision Runge--Kutta methods for the solution of
partial differential equations* (`arXiv:2412.16638v1`).

## Formalization Notes

During formalization of Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina Kormann,
*Performance evaluation of mixed-precision Runge--Kutta methods for the solution of partial
differential equations* (`arXiv:2412.16638v1`), three typographical statement discrepancies were
identified in the compiled LaTeX source. Each discrepancy has a compiling counterexample and a
verified repair in `Papers.arxiv_2412_16638`.

1. **Induction base-case exponent in Appendix A (`Sections/AppendixA.tex:56`)**
   - **Note**: In item 1 ($k = 0$) of the induction proof of
     $\frac{-2}{z - 2} \cdot \left(\frac{z}{2}\right)^k = \frac{-z^k}{2^{k-1} z - 2^k}$, the
     right-hand side prints $2^{-1}$ in place of $2^0$ in the constant denominator term:
     `-(z^0) / (2^{-1} * z - 2^{-1})`. At $z = 0$, the left-hand side evaluates to $1$ whereas the
     printed right-hand side evaluates to $2$.
   - **Formalization**: `Papers.arxiv_2412_16638.appendixA_base_case_printed_rhs_ne` witnesses
     the disagreement at $z = 0$, and `Papers.arxiv_2412_16638.appendixA_base_case_repaired`
     proves the amended identity with $2^0$ for all $z \ne 2$.

2. **Omitted vector-field evaluation in Method `4s3pA` step 5 (`Sections/mixedRK.tex:123`, eq. `(8)`)**
   - **Note**: Equation `(8)` (`mpAstep5`) prints the step readout as
     $u^{n+1} = u^n + \frac{\tau}{2}(y^{(2)} + y^{(4)})$, summing the stage values $y^{(2)}$ and
     $y^{(4)}$ directly rather than their vector-field evaluations $f(y^{(2)})$ and $f(y^{(4)})$.
     For the trivial autonomous ODE $du/dt = 0$ ($f \equiv 0$) with $u^n = 1$ and $\tau = 2$,
     every stage satisfies $y^{(i)} = 1$, so the printed formula yields $u^{n+1} = 3 \ne 1$.
   - **Formalization**: `Papers.arxiv_2412_16638.tableau4s3pA_printed_step5_counterexample`
     exhibits this counterexample, and `Papers.arxiv_2412_16638.tableau4s3pA_stepwise_equiv`
     establishes exact equivalence with the Butcher tableau `ButchertabA` using
     $u^{n+1} = u^n + \frac{\tau}{2}(f(y^{(2)}) + f(y^{(4)}))$.

3. **Printed coefficient $a_{4,2}^\varepsilon$ for Method `4s3pB` (`Sections/mixedRK.tex:150`, Table `ButchertabB`)**
   - **Note**: Table `ButchertabB` prints $a_{4,2}^\varepsilon = 0.051944240459852$
     (repeating $a_{3,1}^\varepsilon$ from Table `ButchertabA`), whereas Grant's SDIRK4(3)
     perturbation satisfies $a_{4,2} + a_{4,2}^\varepsilon = -3/2 = b_2$, giving
     $a_{4,2}^\varepsilon = -3.867724727682735$. With the printed value, the combined tableau
     violates second-order accuracy ($\sum_i b_i c_i \ne 1/2$), violates first-order Grant
     cancellation ($\sum_{i,j} b_i a_{ij}^\varepsilon \ne 0$), and fails $A$-stability (e.g., at
     $z = -100$).
   - **Formalization**: `Papers.arxiv_2412_16638.tableau4s3pBPrinted_not_order_and_not_aStable`
     certifies the failure of order 2, Grant cancellation, and $A$-stability for the printed
     tableau, while `Papers.arxiv_2412_16638.tableau4s3pBRepaired` and
     `Papers.arxiv_2412_16638.tableau4s3pBCombinedExact` formalize the repaired split tableau
     and exact rational SDIRK4(3) base method (order 3, stiffly accurate, $A$-stable, and
     $L$-stable).

## Source & Attribution

- **Title**: *Performance evaluation of mixed-precision Runge--Kutta methods for the solution of partial differential equations*
- **Author(s)**: Ivo Dravins, Marcel Koch, Victoria Griehl, Katharina Kormann
- **Copyright**: Copyright © 2024 Ivo Dravins, Marcel Koch, Victoria Griehl, Katharina Kormann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16638 (`arXiv:2412.16638v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers.arxiv_2412_16638` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized mathematical content**:
  - Slope-variable vs. stage-value Runge--Kutta equivalence (`Sections/mixedRK.tex`, eq. `(2)`).
  - Split mixed-precision $n$-stage corrected implicit midpoint tableau (`Figure 1`), quadrature-stage decoupling $b_i a^{(\varepsilon)}_{ij} = 0$ for $n \ge 2$ ($\mathcal{O}(\varepsilon |\tau|^3)$ perturbation bound without smoothness of $f^\varepsilon - f$), equivalence with the 3-step algorithm (`eq. (3)`), classical order 2 without order 3, semi-discrete linear ODE spectral-radius convergence ($\rho((\tau/2)K) < 1$) and divergence ($\rho((\tau/2)K) > 1$), arbitrary-step $A$-stability (`Appendix A`), and the $k = 0$ induction base-case repair.
  - Grant's smooth-perturbation $\mathcal{O}(\varepsilon |h|^3)$ cancellation theorem under $\sum_{i,j} b_i a^{(\varepsilon)}_{ij} = 0$, together with detailed analyses of Methods `4s3pA`, `4s3pB`, and `4s3pC` (`Subsections 2.2.1–2.2.3`), IEEE 754 binary16/32/64 normal bounds (`Table 5`), half-precision overflow of $1/h^2$ at $h = 0.003$, and FP16 coefficient-truncation stability shrinkage for `4s3pA` (`Figure 2`).
  - Three-dimensional Kronecker-sum preconditioner $P = I_n \otimes I_n \otimes A + I_n \otimes B \otimes I_n + C \otimes I_n \otimes I_n$, spectral diagonalization inverse $P^{-1}$ (`eq. (12)`), directional tensor-product factorization $T_L T_M T_R$ (`eq. (13)`), lexicographical 3D indexing and strided sweeps ($T_R, T_M, T_L$) including GPU/OpenMP `T_M` kernel index extraction (`Section 4`), exact analytical solutions and discrete preconditioner invertibility for the 3D heat and advection test cases (`Section 5.2`), and the small-$\tau$ preconditioned $\ell_2$ condition-number limit $\lim_{\tau \to 0} \kappa_2 = 1$ (`Section 5.6.1`).
- **Experimental benchmarks**: Hardware timing measurements, Ginkgo C++/CUDA/OpenMP kernel benchmark plots, and iterative solver iteration tables (`Sections 4–5`) are empirical performance measurements in the source preprint rather than mathematical theorems and are outside the scope of the Lean formalization.

## Module Map

- [`Papers/arxiv_2412_16638/CorrectedMidpoint.lean`](Papers/arxiv_2412_16638/CorrectedMidpoint.lean): slope/stage RK equivalence, split $n$-stage corrected implicit midpoint method, decoupling, 3-step algorithm equivalence, linear ODE spectral-radius convergence/divergence, and `Appendix A` arbitrary-step $A$-stability.
- [`Papers/arxiv_2412_16638/PerturbedMethods.lean`](Papers/arxiv_2412_16638/PerturbedMethods.lean): smooth-perturbation $\mathcal{O}(\varepsilon |h|^3)$ cancellation theorem and Method `4s3pA` formalization.
- [`Papers/arxiv_2412_16638/DIRKMethodsAndStability.lean`](Papers/arxiv_2412_16638/DIRKMethodsAndStability.lean): Methods `4s3pB` and `4s3pC`, IEEE 754 binary16/32/64 normal bounds, FP16 overflow at $h = 0.003$, and FP16 stability-region shrinkage for `4s3pA`.
- [`Papers/arxiv_2412_16638/FastDiagonalizationAndPDEs.lean`](Papers/arxiv_2412_16638/FastDiagonalizationAndPDEs.lean): 3D Kronecker-sum fast diagonalization, lexicographical 3D tensor sweeps, GPU `T_M` kernel indexing, 3D heat and advection exact solutions and preconditioner invertibility, and small-$\tau$ conditioning limit.
- `## Formalization Notes`: formalization notes and verified repairs for three typographical discrepancies in `arXiv:2412.16638v1`.
