# Reconstruction of Space-Dependent Thermal Conductivity from Sparse Temperature Measurements

Lean 4 formalization of the mathematical theory, discretization, spectral sensitivity analysis, sensor trajectory geometry, and adaptive Fourier-series gradient descent algorithm from Guangting Yu, Shiwei Lan, Kookjin Lee, and Alex Mahalov, *Reconstruction of Space-Dependent Thermal Conductivity from Sparse Temperature Measurements* (`arXiv:2410.22822`, 2024).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Guangting Yu, Shiwei Lan, Kookjin Lee, and Alex Mahalov, *Reconstruction of Space-Dependent Thermal Conductivity from Sparse Temperature Measurements* (`arXiv:2410.22822`, submitted 2024-10-30).

### 1. Sensitivity Decay Time Threshold in Section 2.3 (`article/2_formulation.tex`, lines 217–254)

#### Compiled Source Statement
In Section 2.3 (*Sensitivity analysis*, `article/2_formulation.tex`, lines 217–230), the unnumbered theorem states that for eigenvalues $\lambda_1 \le \cdots \le \lambda_{J-1} < \lambda_J = 0$ of $\Delta x^2 A(a)$ and measurements taken at the same spatial location $s(t_n) = s(t_m)$ with
$$t_n > t_m > \frac{\Delta x^2}{\sqrt{-\lambda_k}} \qquad (k \in \{1, \dots, J-1\}),$$
the earlier measurement $u(t_m, s(t_m))$ is strictly more sensitive to perturbations in $\lambda_k$ than $u(t_n, s(t_n))$. In the proof (`article/2_formulation.tex`, line 253), the time derivative of the modal sensitivity envelope $g_k(t) = \frac{t}{\Delta x^2}\exp\left(\frac{t}{\Delta x^2}\lambda_k\right)$ is written as
$$\frac{\mathrm{d}}{\mathrm{d}t}\left[\frac{t}{\Delta x^2}\exp\left(\frac{t}{\Delta x^2}\lambda_k\right)\right] = \frac{1}{\Delta x^2}\left(1 + \lambda_k \frac{t^2}{\Delta x^2}\right)\exp\left(\frac{t}{\Delta x^2}\lambda_k\right) < 0, \quad \forall t > \frac{\Delta x^2}{\sqrt{-\lambda_k}}.$$

#### Note
1. **Spurious square on $t$ in the derivative and threshold**: Differentiating $\frac{t}{\Delta x^2}\exp\left(\frac{t}{\Delta x^2}\lambda_k\right)$ with respect to $t$ yields a linear factor in $t/\Delta x^2$, not quadratic:
   $$\frac{\mathrm{d}}{\mathrm{d}t}\left[\frac{t}{\Delta x^2}\exp\left(\frac{t}{\Delta x^2}\lambda_k\right)\right] = \frac{1}{\Delta x^2}\left(1 + \lambda_k \frac{t}{\Delta x^2}\right)\exp\left(\frac{t}{\Delta x^2}\lambda_k\right).$$
   Since $\lambda_k < 0$, this derivative is negative if and only if
   $$t > \frac{\Delta x^2}{-\lambda_k},$$
   and is strictly positive on $\left(0, \frac{\Delta x^2}{-\lambda_k}\right)$. Whenever $0 < -\lambda_k < 1$ (which occurs for the low-frequency eigenvalues of $A(a)$ on fine spatial grids, as $-\lambda_{J-1} = O(\Delta x^2)$), one has $\frac{\Delta x^2}{\sqrt{-\lambda_k}} < \frac{\Delta x^2}{-\lambda_k}$, so the envelope $g_k(t)$ strictly increases on $\left(\frac{\Delta x^2}{\sqrt{-\lambda_k}}, \frac{\Delta x^2}{-\lambda_k}\right)$.
2. **Modal non-orthogonality for strict inequality**: The $k$-th modal sensitivity is $\frac{\partial u(t, s(t))}{\partial \lambda_k} = g_k(t)\, \mathbf{e}_{j_m}^\top v_k v_k^\top \mathbf{u}(0)$. If $\mathbf{e}_{j_m}^\top v_k v_k^\top \mathbf{u}(0) = 0$, both partial derivatives vanish identically, so strict inequality requires $\mathbf{e}_{j_m}^\top v_k v_k^\top \mathbf{u}(0) \neq 0$ (otherwise only weak inequality $\ge$ holds).

#### Compiling Counterexample and Adjusted formulation
- **Counterexample (`Papers.arxiv_2410_22822.sensitivity_sqrt_threshold_counterexample` in `SensitivityAnalysis.lean`)**: Take $J = 3$ ($\Delta x = 1/3$), uniform conductivity $a \equiv 1/100$, initial datum $\mathbf{u}_0 = (1, -1, 0)^\top$ (an eigenvector of $\Delta x^2 A(a)$ with eigenvalue $\lambda = -3/100 < 0$), and static sensor $s(t) \equiv 0$. Then
  $$\frac{\Delta x^2}{\sqrt{-\lambda}} = \frac{1/9}{\sqrt{3/100}} \approx 0.6415 < 1 = t_m < 2 = t_n < \frac{100}{27} = \frac{\Delta x^2}{-\lambda},$$
  and the sensitivity strictly increases from $t_m = 1$ to $t_n = 2$ ($9 e^{-27/100} < 18 e^{-54/100}$).
- **Sharp Amended Theorem (`Papers.arxiv_2410_22822.sensitivity_decay_sharp` and `sensitivity_decay_weak` in `SensitivityAnalysis.lean`)**: Replacing $t_m > \frac{\Delta x^2}{\sqrt{-\lambda_k}}$ with $t_n > t_m > \frac{\Delta x^2}{-\lambda_k}$ (together with $\mathbf{e}_{j_m}^\top v_k v_k^\top \mathbf{u}(0) \neq 0$ for strict inequality) restores the exact sensitivity decay conclusion.

### 2. Spatially Constant Heat Source Factor in Duhamel's Formula (`article/2_formulation.tex`, line 235; `article/3_sensor_motion.tex`, line 151)

- In `article/2_formulation.tex`, line 235, the Duhamel integral for a spatially constant heat source $f(t, x) = f(t)$ is written with an exponential weight $\int_0^t e^{t - \tau} f(\tau)\,\mathrm{d}\tau \cdot \mathbf{1}_J$, and in `article/3_sensor_motion.tex`, line 151, the corresponding zero-mode term in Fourier space is written $\mathbf{e}_0 \int_0^t e^{-4\pi^2(t - \tau)} f(\tau)\,\mathrm{d}\tau$.
- Because $A(a)\mathbf{1}_J = 0$ and $D\mathbf{e}_0 = 0$, the matrix exponential acts as the identity on the spatially constant mode ($\exp((t - \tau)A(a))\mathbf{1}_J = \mathbf{1}_J$), so the exact source contribution is $\left(\int_0^t f(\tau)\,\mathrm{d}\tau\right)\mathbf{1}_J$ (proved in `Papers.arxiv_2410_22822.duhamelSolver1D_const_source` in `SemiDiscrete1D.lean`). This source term is independent of $\lambda_k$ ($1 \le k \le J - 1$) and therefore annihilated when differentiating with respect to $\lambda_k$.

## Source & Attribution

- **Title**: *Reconstruction of Space-Dependent Thermal Conductivity from Sparse Temperature Measurements*
- **Author(s)**: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex Mahalov
- **Copyright**: Copyright © 2024 Guangting Yu, Shiwei Lan, Kookjin Lee, Alex Mahalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22822 (`arXiv:2410.22822`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- All definitions, constructions, lemmas, propositions, theorems, and algorithmic invariants are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_22822`.
- **Mathematical scope**: Every theoretical result in Sections 2–4 (Proposition 2.1 on non-recoverability, Lemma 2.2 on Lipschitz stability in $L^2_t L^2_x$ with respect to $L^\infty$ conductivity perturbations, the 1D and 2D periodic finite-difference discretizations and Duhamel ODE solvers, the spectral sensitivity analysis of Section 2.3, the 1D ergodic sensor trajectory, the 2D Lipschitz-curve measure-zero obstruction, the four concentric square sensor orbits on $\mathbb{T}^2$, the 1D Fourier–Toeplitz ODE system, and Algorithm 1 `AdaptiveFS-GD`) as well as the analytical error metrics and benchmark conductivity profiles of Section 5 are formalized. Numerical training logs and empirical plots on synthetic and MNIST test sets in Section 5 are computational experiments outside the theorem-proving scope.
- **Discrepancy note**: A discrepancy in the sensitivity decay threshold of the theorem in Section 2.3 (`article/2_formulation.tex`, lines 228 and 253) is documented with a compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2410_22822.lean`](Papers/arxiv_2410_22822/): Umbrella import module re-exporting the entire formalization.
- [`Papers/arxiv_2410_22822/ContinuousModel1D.lean`](Papers/arxiv_2410_22822/ContinuousModel1D.lean): Quotient lifts between 1-periodic functions and `AddCircle (1 : ℝ)` / `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, classical periodic heat equation predicates, and 1D Proposition 2.1 (`non_recoverability_1d`, `non_recoverability_indistinguishable_1d`) and Lemma 2.2 (`lipschitz_dependence_1d`).
- [`Papers/arxiv_2410_22822/ContinuousModel2D.lean`](Papers/arxiv_2410_22822/ContinuousModel2D.lean): 2D Proposition 2.1 (`non_recoverability_2d`, `non_recoverability_indistinguishable_2d`) and 2D Lemma 2.2 (`lipschitz_dependence_2d`) via periodic double-integral energy estimates and Grönwall's inequality.
- [`Papers/arxiv_2410_22822/SemiDiscrete1D.lean`](Papers/arxiv_2410_22822/SemiDiscrete1D.lean): 1D uniform periodic grid, energy-conservative stiffness matrix $A(a)$, symmetry, negative semi-definiteness, constant kernel, spectral gap ($J - 1$ strictly negative eigenvalues and simple $0$ eigenvalue), Duhamel ODE solver, nearest-neighbor circle-distance extraction, and least-squares data-misfit loss.
- [`Papers/arxiv_2410_22822/SensitivityAnalysis.lean`](Papers/arxiv_2410_22822/SensitivityAnalysis.lean): Spectral expansion of extracted Duhamel solutions under spatially constant sources, modal sensitivity derivatives, envelope monotonicity, sharp repaired sensitivity decay theorem (`sensitivity_decay_sharp`), compiling counterexample to the unamended $\Delta x^2 / \sqrt{-\lambda_k}$ threshold (`sensitivity_sqrt_threshold_counterexample`), and large-time equilibrium convergence.
- [`Papers/arxiv_2410_22822/SensorOrbits2D.lean`](Papers/arxiv_2410_22822/SensorOrbits2D.lean): 2D torus 5-point periodic finite-difference semi-discretization and Duhamel solver, 1D constant-speed surjective sensor trajectory, Lebesgue measure-zero and discrete step-count obstructions on $\mathbb{T}^2$, and the four concentric counterclockwise square sensor orbits on $[0, 1]^2$.
- [`Papers/arxiv_2410_22822/FourierToeplitz.lean`](Papers/arxiv_2410_22822/FourierToeplitz.lean): Fourier–Toeplitz ODE system on `AddCircle (1 : ℝ)`, frequency kernel $\ker(D) = \mathrm{span}\{\mathbf{e}_0\}$, and canonical initial conditions and heat sources.
- [`Papers/arxiv_2410_22822/AdaptiveDoFAndBenchmarks.lean`](Papers/arxiv_2410_22822/AdaptiveDoFAndBenchmarks.lean): Fourier log-conductivity parameterization and Toeplitz band truncation, 1D and 2D MSE losses, Algorithm 1 (`AdaptiveFS-GD`) dimension bounds, relative error metrics, and explicit 1D/2D benchmark conductivity profiles.
- `## Formalization Notes`: Statement discrepancy notes and compiling counterexample.
