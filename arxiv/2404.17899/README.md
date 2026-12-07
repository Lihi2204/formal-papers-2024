# Stability of the Regular $n$-Gon Rotating Equilibria with Logarithm Interaction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anna-Monika Muscas, Daniel Pașca, and Cristina Stoica, *Stability of the regular $n$-gon rotating equilibria with logarithm interaction* (`arXiv:2404.17899`), corresponding to `main.tex`.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in `main.tex` (`arXiv:2404.17899`, submitted 2024-04-27) during formalization in Lean 4, together with their amended statements and compiling counterexamples.

### 1. Boundary Ring $n = 7$ in the Central-Massless Stability Theorem (`\label{th: sec}`, `main.tex:1166–1168`)

- **Compiled source statement**: Theorem `\label{th: sec}` (`main.tex:1166–1168`) states that in the planar $n$-body problem with logarithmic interaction and no central mass, the regular $n$-gon relative equilibrium is linearly stable if and only if $n = 2, 3, 4, 5, 6$.
- **Note**: Throughout Sections 4 and 5 (`main.tex:819, 834–838, 1131–1154`), linear stability is defined spectrally as the condition that all $4n$ eigenvalues of the linearization matrix have zero real part ($\mathrm{Re}(\lambda) = 0$), which reduces for each Fourier mode $j \in \{0, \dots, n - 1\}$ to $P_j \ge 0$, i.e., $q_n(j) := j^2 - jn + 2(n - 1) \ge 0$ (`main.tex:1153`). The discriminant $\Delta = n^2 - 8n + 8$ of $q_n(j)$ is negative for $n \in \{2, 3, 4, 5, 6\}$ (where $q_n(j) > 0$ strictly for all $j$), equals $+1 > 0$ at $n = 7$, and is at least $8$ for $n \ge 8$. At $n = 7$, the integer roots of $q_7(j) = j^2 - 7j + 12 = (j - 3)(j - 4) = 0$ are $j = 3$ and $j = 4$. Consequently, at $n = 7$, modes $j = 3$ and $j = 4$ yield $P_3 = P_4 = 0$ (mirroring the rotational symmetry mode $j = 0$), so their quartic characteristic polynomials $\lambda^4 + 2\omega^2\lambda^2 = \lambda^2(\lambda^2 + 2\omega^2)$ have roots $\lambda \in \{0, 0, \pm i\sqrt{2}\omega\}$, all of which are purely imaginary ($\mathrm{Re}(\lambda) = 0$). Strict positivity $P_j > 0$ for all $j \neq 0$ holds if and only if $n \in \{2, 3, 4, 5, 6\}$, whereas spectral linear stability ($\mathrm{Re}(\lambda) = 0$ for all eigenvalues) holds if and only if $n \in \{2, 3, 4, 5, 6, 7\}$.
- **Formalization and counterexample**: In [`NoCentralMassStability.lean`](Papers/arxiv_2404_17899/NoCentralMassStability.lean), `isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff` proves spectral linear stability holds if and only if $n \in \{2, 3, 4, 5, 6, 7\}$, `forall_modeProdP_pos_iff` proves strict positivity $P_j > 0$ for $j \neq 0$ holds if and only if $n \in \{2, 3, 4, 5, 6\}$, and `isSpectrallyLinearlyStable_massless_seven_witness` together with `massless_seven_zero_mode_witness` provide a compiling witness at $n = 7, r = 1, \omega = \sqrt{3}$ where $P_3 = P_4 = 0$ and all eigenvalues are purely imaginary.

### 2. Kronecker Delta Index in `\label{s1}` and `\label{eq: main_lin}` (`main.tex:790, 796, 807`)

- **Compiled source statement**: In `\label{ee1}` (`main.tex:769–770`), the off-diagonal entries of the mode-$j$ stiffness block are given correctly with $n\delta_{j=1}$ in the $(0, 1)$ entry and $n\delta_{j=n-1}$ in the $(1, 0)$ entry. In the ensuing $2 \times 2$ determinant displays `\label{s1}` (`main.tex:790, 796`) and `\label{eq: main_lin}` (`main.tex:807`), both factors are printed with $n\delta_{j=1}$ instead of $n\delta_{j=1}$ in the first factor and $n\delta_{j=n-1}$ in the second factor (the latter is subsequently used in `\label{s14}` at `main.tex:870–871`).
- **Formalization and counterexample**: In [`Linearization.lean`](Papers/arxiv_2404_17899/Linearization.lean), `modeCharPoly` and `charpoly_centralLinearizationMatrix` use the exact $(0, 1)$ and $(1, 0)$ entries from `\label{ee1}`, and `counterexample_eq_main_lin_delta_typo` proves that duplicating $\delta_{j=1}$ in both factors disagrees with `modeCharPoly` at $n = 3, j = 2, r = 1, \omega = 1, \mu = 1/2$ (producing constant term $0$ instead of $-7/36$).

### 3. Additional Typographical and Endpoint Notes (`main.tex:387, 466, 472, 518, 991–993, 1087, 1094, 1150`)

- **Linearized outer force phase (`\label{st10}`, `main.tex:387`)**: The coefficient of $\delta\overline{w}_j$ in `\label{st10}` is typeset with $e^{-i\theta_{k-j}}$ rather than $e^{+i\theta_{k-j}}$ (whereas `\label{st15}` uses $e^{+i\theta_{k-j}}$, matching the differential of $\varepsilon_{k,j}/|\varepsilon_{k,j}|^2$ in `logForceDeriv_equilibrium_outer`).
- **Summand index in `\label{st19}`–`\label{st20}` (`main.tex:466, 472`)**: Inside the sum over $k \neq j, n$, the perturbation variable is typeset as $\delta\overline{w}_j$ (respectively $\delta w_j$) instead of $\delta\overline{w}_k$ (respectively $\delta w_k$), matching `\label{st15}`–`\label{st16}` and `linearizedCorotatingAccel_reduced`.
- **Subdiagonal circulant block (`\label{cm1}`, `main.tex:518`)**: The $(1, 0)$ block of the stiffness matrix is typeset as $N_1$ rather than $N_{n-1}$ (as written in `\label{cm5}` and `\label{cm7}` and formalized in `stiffnessBlockSeq`).
- **Central-massless block and determinant scaling (`\label{wcm5}`, `main.tex:1087, 1094, 1150`)**: In `\label{wcm5}`, the matrix $D$ omits the minus sign before the off-diagonal $b$-block and $N_k$ omits the $1/r^2$ prefactor (both present in `\label{wcm2}` and `\label{wcm8}`); in the unnumbered display following `\label{wcm11}` (`main.tex:1150`), the overall positive factor $\omega^4 = (n - 1)^2/(4r^4) > 0$ from `\label{wcm11}` is omitted (`masslessModeProdP_eq` retains $\omega^4$).
- **Endpoint conventions in Theorem `\label{th: main}` (`main.tex:991, 993`)**: For $n = 3$, `\label{th: main}` states "if $\mu = 1$", while Remark `\label{coro2}` (`main.tex:884`) states "iff $\mu = 1$" under $0 < \mu \le 1$; for $4 \le n \le 9$, `\label{th: main}` writes the half-open interval $\mu \in [4/(n-1)^2, 1)$ under $\mu \in (0, 1)$, whereas under $0 < \mu \le 1$ the endpoint $\mu = 1$ also remains spectrally stable (`central_mass_stability_classification` and `central_mass_stability_classification_lt_one` formalize both).

## Source & Attribution

- **Title**: *Stability of the regular $n$-gon rotating equilibria with logarithm interaction*
- **Author(s)**: Anna-Monika Muscas, Daniel Pasca, Cristina Stoica
- **Copyright**: Copyright © 2024 Anna-Monika Muscas, Daniel Pasca, Cristina Stoica (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17899 (`arXiv:2404.17899v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate algebraic and trigonometric identities, Fourier block-diagonalizations, and main stability theorems in `main.tex` are formalized inside `namespace Papers.arxiv_2404_17899` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Coverage | Main Results |
|:--- |:--- |:--- |
| [`RelativeEquilibrium.lean`](Papers/arxiv_2404_17899/RelativeEquilibrium.lean) | Section 2 (`\label{e1}`–`\label{eq-RE-Newton}`), Section 5 | Dimensional and dimensionless logarithmic $(n + 1)$-body ODEs, rescaling (`logAccelDimensional_rescale`, `isLogNBodySolution_of_dimensional`), angular-velocity relations $r^2\omega^2 = 1 + \mu(n - 1)/2$ (`isLogNBodySolution_ngonRelativeEquilibrium_iff`) and $r^2\omega^2 = (n - 1)/2$ (`isMasslessLogNBodySolution_ngon_iff`), and Newtonian comparison (`newtonianAngularVelSq_iff`). |
| [`Linearization.lean`](Papers/arxiv_2404_17899/Linearization.lean) | Section 3 (`\label{st2}`–`\label{eq: main_lin}`) | Co-rotating coordinates (`toCorotating`, `fromCorotating`), real Fréchet derivative of $z \mapsto z / \lvert z\rvert^2$ (`hasFDerivAt_logForceMap`), center-of-mass momentum elimination (`hasFixedCenterOfMass_corotating_iff`), $4n \times 4n$ block-circulant linearization matrix (`centralLinearizationMatrix`), and discrete Fourier characteristic polynomial factorization (`charpoly_centralLinearizationMatrix`). |
| [`BiquadraticStability.lean`](Papers/arxiv_2404_17899/BiquadraticStability.lean) | Sections 4–5 (`main.tex:819–825`, `1131–1140`) | Purely-imaginary-root criterion `AllRootsPurelyImaginary (biquadraticPoly a b) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a ^ 2 - 4 * b` (`biquadratic_allRootsPurelyImaginary_iff`) and spectral linear stability predicate (`IsSpectrallyLinearlyStable`). |
| [`CentralMassStability.lean`](Papers/arxiv_2404_17899/CentralMassStability.lean) | Section 4 (`\label{s8}`–`\label{th: main}`) | Mode-by-mode analysis for $j = 0$, $j = 1, n - 1$, and $2 \le j \le n - 2$, Remarks `\label{coro1}`–`\label{coro2}`, complete central-mass stability classification (`central_mass_stability_classification`, `central_mass_stability_classification_lt_one`), and concrete parameter witnesses. |
| [`NoCentralMassStability.lean`](Papers/arxiv_2404_17899/NoCentralMassStability.lean) | Section 5 (`\label{wcm2}`–`\label{th: sec}`) | Central-massless co-rotating linearization (`masslessLinearizationMatrix`), Fourier factorization (`charpoly_masslessLinearizationMatrix`), exact stability equivalence $n \in \{2, 3, 4, 5, 6, 7\}$ (`isSpectrallyLinearlyStable_masslessLinearizationMatrix_iff`), strict mode-positivity equivalence $n \in \{2, 3, 4, 5, 6\}$ (`forall_modeProdP_pos_iff`), and $n = 7$ zero-mode witnesses. |
| [`../Papers/arxiv_2404_17899.lean`](Papers/arxiv_2404_17899/) | Umbrella export | Exports all five submodules of `Papers.arxiv_2404_17899`. |

Reusable finite Fourier cosecant-squared and discrete cotangent sum identities used in Sections 2–5 are formalized in `PaperLib.Analysis.TrigonometricSum.CosecantSum`.
