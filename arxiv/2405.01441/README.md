# Stability of the Poincaré–Korn Inequality

Lean 4 formalization of **Thomas A. Courtade** and **Max Fathi**, *"Stability of the Poincaré–Korn Inequality"*, *Archive for Rational Mechanics and Analysis* (`arXiv:2405.01441v1`, DOI `10.1007/s00205-025-02127-7`), in `namespace Papers.arxiv_2405_01441` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stability of the Poincaré–Korn Inequality*
- **Author(s)**: Thomas A. Courtade, Max Fathi
- **Copyright**: Copyright © 2024–2025 Thomas A. Courtade, Max Fathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01441 (`arXiv:2405.01441v1`), published in *Archive for Rational Mechanics and Analysis*, DOI: https://doi.org/10.1007/s00205-025-02127-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

All definitions, propositions, lemmas, theorems, corollaries, questions, and conjectures in `main.tex` (`arXiv:2405.01441v1`) are formalized on genuine `Mathlib` and `TauCeti` measure-theoretic, functional-analytic, and Sobolev carriers under standard Lean axioms:

1. **Section 1 — Introduction, Definitions, Proposition 1, Proposition 2, Theorem 1, and Corollary 1**:
   - **Definition 1 and Eq. (1) (`main.tex:85–91`)**: Admissible vector fields `IsAdmissiblePKField`, symmetrized gradient `symGrad`, antisymmetric linear maps `antisymCLMSubmodule`, $L^2(\mu)$ orthogonal projection `antisymProj`, `PoincareKornInequality` (Eq. (1)), and optimal constant `poincareKornConstant` (`Defs.lean`, `PoincareKorn.lean`).
   - **Weighted Korn Inequality & Proposition 1 (`main.tex:98–100, 109–113`, citing `[CDHMM, Theorem 1]`)**:
     - Part A: `poincareKornConstant_stdGaussian` and `poincareKornConstant_stdGaussian_euclideanSpace` ($C_{PK}(\gamma) = 1$ for $n \ge 2$), contrasted with `poincareKornConstant_stdGaussian_of_finrank_eq_one` ($1/2$ for $n = 1$) and `poincareKornConstant_stdGaussian_of_finrank_eq_zero` ($0$ for $n = 0$) (`GaussianPoincareKorn.lean`, `GaussianPoincareKornLowDim.lean`).
     - Part B: Weighted Korn inequality `exists_weightedKornInequality` (`WeightedKorn.lean`) and implication $C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$ for centered $C^2$ densities $d\mu = e^{-\phi}\,dx$ satisfying $\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 : \|\nabla^2 \phi(x)\|^2 \le \varepsilon \|\nabla \phi(x)\|^2 + C_\varepsilon$, proved in both Hilbert–Schmidt (`poincareKornConstant_lt_top_of_poincareConstant_lt_top`) and operator-norm (`poincareKornConstant_lt_top_of_poincareConstant_lt_top_opNorm`) formulations, and combined in `proposition_one` (`WeightedPoincareKorn.lean`).
   - **Conjecture 1 (`main.tex:118–120`) & Proposition 2 / Appendix A (`main.tex:123–125, 581–602`)**: Gaussian rigidity $\mu = \gamma$ for centered isotropic strongly log-concave measures $d\mu = e^{-\phi}\,dx$ with $\nabla^2 \phi \ge I_n$ (`eq_stdGaussian_of_hessian_ge_id`, `eq_stdGaussian_of_strongConvexOn_one`, `eq_stdGaussian_of_lipschitzWith_one_map` in `LogConcaveRigidity.lean`, and `conjecture_cdhmm` in `Stability.lean`).
   - **Definition 2 (`main.tex:127–138`)**: Fourth-order moment assumption `MomentAssumption`, Gaussian satisfaction `momentAssumption_stdGaussian`, and non-Gaussian product measure examples (`MomentAssumption.lean`).
   - **Definition 3 (`main.tex:153–159`)**: Zolotarev distance of order $2$ (`zolotarevDist2`), identity of indiscernibles (`zolotarevDist2_eq_zero_iff`), and Talagrand–Bobkov–Houdré comparison $W_2(\mu, \gamma) \le 2\sqrt{d_{\mathrm{Zol},2}(\mu, \gamma)}$ (`w2Dist_le_two_mul_sqrt_zolotarevDist2` in `Zolotarev.lean`).
   - **Theorem 1 (`main.tex:163–169`)**: Quantitative Zolotarev stability
     $$d_{\mathrm{Zol},2}(\mu, \gamma) \le \frac{5}{2}\left(1 + \frac{10}{\sqrt{3}}\right) n^2 \sqrt{C_{PK}(\mu)(C_{PK}(\mu) - 1)} < 20 n^2 \sqrt{C_{PK}(\mu)(C_{PK}(\mu) - 1)}$$
     for every probability measure $\mu$ on $\mathbb{R}^n$ ($n \ge 2$) satisfying `MomentAssumption μ`, proved in `zolotarevDist2_stdGaussian_le`, `zolotarevDist2_stdGaussian_le_twenty`, `zolotarevDist2_stdGaussian_le_of_ne_top`, and `poincareKorn_stability` (`Stability.lean`).
   - **Question 1 (`main.tex:144–146`)**: Asks whether $C_{PK}(\mu) \ge C_{PK}(\gamma)$ with equality only if $\mu = \gamma$ under `MomentAssumption μ`.
   - **Corollary 1 (`main.tex:172–174`)**: Affirmatively resolves Question 1 via the equality characterization $C_{PK}(\mu) = C_{PK}(\gamma) \iff \mu = \gamma$ under `MomentAssumption μ` for $n \ge 2$ (`eq_stdGaussian_of_poincareKornConstant_eq`, `poincareKornConstant_eq_stdGaussian_iff` in `Stability.lean`).

2. **Section 2 — Variational Approximate Stein Identity, Barbour's Method, and Proof of Theorem 1**:
   - **Lemma 1 (`main.tex:206–219, 389–460`)**: Matrix approximate Stein identity with constant `approxSteinConst` $= 1 + 10/\sqrt{3} < 7$ (`approx_stein_identity`, `exact_stein_identity_of_poincareKornConstant_eq_one` in `ApproxStein.lean`), together with `poincareKornConstant_threePointProductMeasure_eq_top` showing `MomentAssumption` alone allows $C_{PK}(\mu) = \infty$ on discrete measures.
   - **Proposition 3 (`main.tex:272–275`) & Footnote 2 (`main.tex:274`)**: Extremal-inspired test vector fields $u_{ij}$ (`candidateField`), moment-assumption orthogonality to $\mathcal{A}$ (`antisymProj_candidateField`), lower bound $1 \le C_{PK}(\mu)$ (`one_le_poincareKornConstant`), and non-vanishing antisymmetric projection witness without third-moment vanishing (`momentAntisymMatrix_candidateField_distinct` in `CandidateField.lean`, `Stability.lean`).
   - **Lemma 2 (`main.tex:290–295`)**: Variational approximate Euler–Lagrange inequality for perturbations around $u_{ij}$ (`approx_euler_lagrange` and `exact_euler_lagrange_of_extremizer` in `ApproxEulerLagrange.lean`) and coordinate $L^2(\mu)$ upgrade (`ScalarLpUpgrade.lean`).
   - **Lemma 3 (`main.tex:474–499`, Eqs. (7)–(9)) & Centered Barbour Estimates (`main.tex:500–533`, Eqs. (10)–(12))**: Ornstein–Uhlenbeck semigroup and Barbour's generator formula `barbourSol` (repaired Eq. (7)), Poisson Stein PDE `barbourSol_stein_pde` (Eq. (8)), higher-order Hilbert–Schmidt regularity bounds `multilinearHsNorm_iteratedFDeriv_barbourSol_le` (Eq. (9)), uniform Hessian Hilbert–Schmidt bound `eucHsSq_fderiv_barbourSol_le` ($\le 1/4$, i.e. $\|D\varphi_f\|_{\mathrm{HS}} \le 1/2$, Eq. (10)), repaired centered test function `centeredTestFn` ($Q = 2 D\varphi_f(0)$), moment-difference invariance `integral_sub_centeredTestFn_eq` (Eq. (14)), and sharp centered Barbour bounds `norm_barbourCenteredSol_le` ($\|\varphi_g(x)\| \le \|x\|$) and `norm_barbourCenteredSol_le_half_sq` ($\|\varphi_g(x)\| \le \frac{1}{2}\|x\|^2$) (`SteinSemigroup.lean`, `BarbourGen.lean`, `BarbourRegularity.lean`, `SteinRegularity.lean`, `CenteredSteinTest.lean`).
   - **Second-Order Stein Kernel Matrix (`main.tex:536–575`, Eqs. (13)–(18))**: Singular kernel $V(x) = \|x\|^{-2} x \varphi_g(x)^T$ (`steinKernelMatrix`) and smooth radial regularizations $V_\delta(x) = (\|x\|^2 + \delta^2)^{-1} x \varphi_g(x)^T$ (`steinKernelMatrixReg`), entrywise $L^2(\mu)$ gradient bound $\|\nabla [V]_{ij}\|_{L^2(\mu)} \le 5/2$ (`l2Norm_gradient_steinKernelMatrix_le`), and passage $\delta \downarrow 0$ (`Stability.lean`).

## Module Map

- `Papers/arxiv_2405_01441.lean`: Top-level umbrella exporting all 31 modules below.
- `Papers/arxiv_2405_01441/Defs.lean`: Antisymmetric continuous linear maps $\mathcal{A}$, Hilbert–Schmidt inner product, symmetrized/antisymmetrized gradients, centered and isotropic measure predicates.
- `Papers/arxiv_2405_01441/PoincareKorn.lean`: Admissible vector-field class $\mathcal{C}(\mu)$, `PoincareKornInequality`, `poincareKornConstant`, $L^2(\mu)$ projection `antisymProj`, and counterexample to the minus-sign typo in `main.tex:83`.
- `Papers/arxiv_2405_01441/MomentAssumption.lean`: Fourth-order `MomentAssumption`, Gaussian verification, and discrete three-point product measure satisfying `MomentAssumption`.
- `Papers/arxiv_2405_01441/Zolotarev.lean`: Zolotarev distance of order $2$ (`zolotarevDist2`), metric separation, and $W_2 \le 2\sqrt{d_{\mathrm{Zol},2}}$ comparison.
- `Papers/arxiv_2405_01441/CandidateField.lean`: Extremal-inspired test vector fields $u_{ij}$ and Proposition 3 ($C_{PK}(\mu) \ge 1$ under `MomentAssumption`).
- `Papers/arxiv_2405_01441/ApproxEulerLagrange.lean`: Variational perturbation argument and Lemma 2 (`approx_euler_lagrange`).
- `Papers/arxiv_2405_01441/ScalarLpUpgrade.lean`: Distributional-to-$L^2(\mu)$ upgrade helpers for coordinate perturbations.
- `Papers/arxiv_2405_01441/ApproxStein.lean`: Matrix Stein operator `steinMatrixOp` and Lemma 1 (`approx_stein_identity`).
- `Papers/arxiv_2405_01441/MehlerSemigroup.lean`: Mehler Ornstein–Uhlenbeck semigroup and Gaussian integration by parts.
- `Papers/arxiv_2405_01441/SecondOrderGaussianPoincare.lean`: Second-order Gaussian Poincaré inequality via Mehler semigroup interpolation.
- `Papers/arxiv_2405_01441/GaussianBochnerIdentity.lean`: Centered $C^3$ Gaussian Bochner–Korn identity.
- `Papers/arxiv_2405_01441/GaussianKornCompact.lean`: Gaussian Poincaré–Korn inequality on $C^3_c$ vector fields.
- `Papers/arxiv_2405_01441/GaussianConvolutionApprox.lean`: Gaussian/Lebesgue comparison and `symGrad` commutation with bump convolution.
- `Papers/arxiv_2405_01441/GaussianAdmissibleApprox.lean`: Bump-convolution and radial-cutoff density extension to $\mathcal{C}(\gamma)$.
- `Papers/arxiv_2405_01441/GaussianPoincareKorn.lean`: Proposition 1 Part A ($C_{PK}(\gamma) = 1$ for $n \ge 2$).
- `Papers/arxiv_2405_01441/GaussianPoincareKornLowDim.lean`: Sharp low-dimensional Gaussian constants $C_{PK}(\gamma) = 1/2$ ($n = 1$) and $0$ ($n = 0$).
- `Papers/arxiv_2405_01441/StrongLogConcaveIBP.lean`: Integration by parts and Bakry–Émery variance bound for strongly log-concave densities.
- `Papers/arxiv_2405_01441/LogConcaveRigidity.lean`: Proposition 2 and Appendix A (Gaussian rigidity under $\nabla^2 \phi \ge I_n$).
- `Papers/arxiv_2405_01441/SteinSemigroup.lean`: Smooth Ornstein–Uhlenbeck spatial derivatives up to third order.
- `Papers/arxiv_2405_01441/BarbourGen.lean`: Barbour vector field `barbourSol` and centered scalar potential `barbourPotential`.
- `Papers/arxiv_2405_01441/BarbourRegularity.lean`: Uniform $C^2$ Hilbert–Schmidt and higher-order derivative bounds on `barbourSol` (Lemma 3 regularity).
- `Papers/arxiv_2405_01441/SteinRegularity.lean`: Stein's Poisson PDE for `barbourSol` and uncentered integral divergence witnesses.
- `Papers/arxiv_2405_01441/CenteredSteinTest.lean`: Repaired centered test function $g$, Taylor bounds on $\varphi_g$, and three source-discrepancy counterexample theorems.
- `Papers/arxiv_2405_01441/Stability.lean`: Second-order Stein kernel matrix, Theorem 1, Corollary 1, Question 1, Conjecture 1, and Footnote 2 witness.
- `Papers/arxiv_2405_01441/WeightedSobolev.lean`: Weighted $H^1(\mu)$ Hilbert space, Agmon's inequality, finite second moments under `PoincareInequality`, and local `TauCeti.W1p` restriction.
- `Papers/arxiv_2405_01441/WeightedEllipticBochner.lean`: Drift-Laplacian $L\eta = -\Delta\eta + \langle \nabla\phi, \nabla\eta \rangle$, third-derivative-free smooth Bochner identity, and $H^2(\mu)$ coercivity.
- `Papers/arxiv_2405_01441/WeightedEllipticSolver.lean`: $C^1_c$ inclusion into `WeightedH1 μ` and Lax–Milgram weak drift-Laplacian solver.
- `Papers/arxiv_2405_01441/WeightedEllipticInterior.lean`: Interior $W^{2,2}$ elliptic regularity on bounded balls for weak drift-Laplacian solutions.
- `Papers/arxiv_2405_01441/WeightedEllipticL2.lean`: Smooth radial cutoffs in $W^{2,2}_0$, Meyers–Serrin smooth approximation, and $L^2_0(\mu)$ density of $\{L\eta : \eta \in C^\infty_c\}$.
- `Papers/arxiv_2405_01441/WeightedKorn.lean`: $L^2_0(\mu)$ variance duality, pointwise Korn second-derivative identity, and smooth weighted Korn inequality.
- `Papers/arxiv_2405_01441/WeightedPoincareKorn.lean`: Smooth weighted Poincaré–Korn inequality, density extension to $\mathcal{C}(\mu)$, and Proposition 1 Part B (`proposition_one`).

## Formalization Notes

Five minor algebraic/convergence discrepancies in `arXiv:2405.01441v1` (`main.tex` lines 83, 477, 506/514–518, 527, and 531) are resolved via sharp repairs with companion counterexample theorems under standard Lean axioms so that every downstream theorem in the paper holds as stated, as detailed below.

**Source**: Thomas A. Courtade and Max Fathi, *"Stability of the Poincaré–Korn Inequality"*, `arXiv:2405.01441v1` (`main.tex`), *Archive for Rational Mechanics and Analysis* (DOI `10.1007/s00205-025-02127-7`).

All main results of the paper (Propositions 1–3, Lemmas 1–3, Theorem 1, Corollary 1, Question 1, and Conjecture 1) hold under standard Lean axioms once five local sign, centering, and prefactor discrepancies in `arXiv:2405.01441v1` are repaired. Each item below cites the exact line in `main.tex`, records the public counterexample theorem proved under standard Lean axioms in `namespace Papers.arxiv_2405_01441`, and states the sharp repair used in the formalization.

---

### 1. Minus-Sign Typo in the Display Definition of $\nabla_s u$ (`main.tex:83`)

- **Source statement (`main.tex:83`, `arXiv:2405.01441v1`)**: Defines the symmetrized gradient as $\nabla_s u := \frac{1}{2}((\nabla u) - (\nabla u)^T)$, whereas lines 93, 264 ($\mathcal{A} \subset \ker(\nabla_s)$), and 356 ($2[\nabla_s u]_{k\ell} = \partial_k u_\ell + \partial_\ell u_k$) use the plus sign $\frac{1}{2}((\nabla u) + (\nabla u)^T)$.
- **Counterexample theorem**: `Papers.arxiv_2405_01441.exists_counterexample_antisymGrad_stdGaussian` (`PoincareKorn.lean`) proves that for every $n \ge 2$, the smooth polynomial field $u(x) = (x_0^2 - 1) e_0$ on $\mathbb{R}^n$ satisfies $\int u\,d\gamma = 0$ and `antisymGrad u = 0` identically, while $\inf_{A \in \mathcal{A}} \int \|u(x) - A x\|^2\,d\gamma(x) = 2 > 0$, contradicting $C_{PK}(\gamma) = 1$ (Proposition 1) under the minus sign.
- **Repair**: `Papers.arxiv_2405_01441.symGrad` defines $\nabla_s u(x) = \frac{1}{2}(Du(x) + Du(x)^\dagger)$ (`Defs.lean`), matching lines 93, 264, and 356.

---

### 2. Uncentered Improper Integral in Barbour's Formula (`main.tex:477`, Eq. (7) in Lemma 3)

- **Source statement (`main.tex:477`, Eq. (7) in Lemma 3, `arXiv:2405.01441v1`)**: Writes $\varphi_f(x) := \nabla \int_0^\infty P_t f(x)\,dt$ before moving $\nabla$ inside the time integral. When $\int f\,d\gamma \ne 0$, $P_t f(x) \to \int f\,d\gamma \ne 0$ as $t \to \infty$, so $\int_0^\infty P_t f(x)\,dt$ diverges on $[0, \infty)$.
- **Counterexample theorems**: `Papers.arxiv_2405_01441.not_integrableOn_ouSemigroup_const_one` and `Papers.arxiv_2405_01441.exists_affine_integrable_not_integrableOn_ouSemigroup` (`SteinRegularity.lean`) exhibit smooth functions $f$ with bounded Hessian (including $f \equiv 1$, where $\|\nabla^2 f\|_2 = 0 \le 1$, and nonconstant affine $f$) for which $t \mapsto P_t f(x)$ is not integrable on $[0, \infty)$.
- **Repair**: `Papers.arxiv_2405_01441.barbourSol` defines $\varphi_f(x) = \int_0^\infty e^{-t} P_t(\nabla f)(x)\,dt$ directly (`BarbourGen.lean`), which converges unconditionally under $\|\nabla^2 f\|_{\mathrm{op}} \le 1$ and equals the gradient of the centered potential $\Psi_f(x) = \int_0^\infty (P_t f(x) - \int f\,d\gamma)\,dt$ (`gradient_barbourPotential` in `SteinRegularity.lean`).

---

### 3. Missing Factor of $2$ Off the Diagonal in $[Q]_{ij}$ (`main.tex:506` and `514–518`)

- **Source statement (`main.tex:506` and `514–518`, `arXiv:2405.01441v1`)**: Defines $[Q]_{ij} := (1 + \delta_{ij})[\nabla \varphi_f(0)]_{ij}$ for $g(x) = f(x) - a^T x - \frac{1}{2} x^T Q x$ and claims that $g$ solves the Stein Poisson equation (Eq. (11)) with $\varphi_g(x) = \varphi_f(x) - \varphi_f(0) - \nabla \varphi_f(0) x$ (so $\nabla \varphi_g(0) = 0$). For $i \ne j$, $P_t(x_i x_j) = e^{-2t} x_i x_j$ has Barbour integral $\int_0^\infty e^{-2t}\,dt = \frac{1}{2}$, so $\varphi_{\frac{1}{2} x^T Q x}(x) = \frac{1}{2} Q x$ for every symmetric matrix $Q$ (both on and off the diagonal); achieving $\varphi_g(x) = \varphi_f(x) - \varphi_f(0) - \nabla \varphi_f(0) x$ therefore requires $Q = 2 \nabla \varphi_f(0)$, i.e., $[Q]_{ij} = 2[\nabla \varphi_f(0)]_{ij}$ for all $i, j$.
- **Counterexample theorem**: `Papers.arxiv_2405_01441.exists_counterexample_centeredTestFn_offDiag` (`CenteredSteinTest.lean`) proves for every $n \ge 2$ that $f(x) = \frac{1}{2} x_0 x_1$ satisfies $\sup_y \|\nabla^2 f(y)\|_{\mathrm{HS}}^2 \le 1$, whereas under $[Q_{\mathrm{paper}}]_{ij} = (1 + \delta_{ij})[D\varphi_f(0)]_{ij}$ the resulting function $g_{\mathrm{paper}}(y) = \frac{1}{4} y_0 y_1$ violates Stein's PDE (Eq. (11)) with $\varphi_g$ at $x = e_0 + e_1$ (giving $g_{\mathrm{paper}}(x) - \int g_{\mathrm{paper}}\,d\gamma = \frac{1}{4} \ne 0 = \langle x, \varphi_g(x) \rangle - \operatorname{Tr}(D\varphi_g(x))$).
- **Repair**: `Papers.arxiv_2405_01441.centeredTestFn` sets $g(x) = f(x) - \langle \varphi_f(0), x \rangle - \langle D\varphi_f(0) x, x \rangle$ ($Q = 2 D\varphi_f(0)$), satisfying $\varphi_g(0) = 0$, $D\varphi_g(0) = 0$, Stein's PDE (Eq. (11)), and $\int g\,d\mu - \int g\,d\gamma = \int f\,d\mu - \int f\,d\gamma$ (`fderiv_barbourCenteredSol_zero`, `barbourCenteredSol_stein_pde`, and `integral_sub_centeredTestFn_eq` in `CenteredSteinTest.lean`).

---

### 4. Factor of $1/2$ in the Linear Bound on $|\varphi_g(x)|$ (`main.tex:527`)

- **Source statement (`main.tex:527`, `arXiv:2405.01441v1`)**: Claims $|\varphi_g(x)| \le \frac{1}{2}|x|$ from $\sup_x \|\nabla \varphi_f(x)\|_2 \le \frac{1}{2}$ and $\varphi_g(x) = \varphi_f(x) - \varphi_f(0) - D\varphi_f(0) x$. Because both $\|D\varphi_f\|_{\mathrm{op}} \le \frac{1}{2}$ and $\|D\varphi_f(0)\|_{\mathrm{op}} \le \frac{1}{2}$ can contribute $\frac{1}{2}|x|$ in the same direction when $D\varphi_f(x)$ flips sign at large $|x|$, the sharp slope is $\frac{1}{2} + \frac{1}{2} = 1$.
- **Counterexample theorem**: `Papers.arxiv_2405_01441.exists_counterexample_barbourCenteredSol_half_norm` (`CenteredSteinTest.lean`) constructs in every nontrivial finite-dimensional inner product space $E$ (with a unit vector $v$) the smooth function $f(y) = h(\langle v, y \rangle)$, where
  $$h(s) = 20 s \arctan(s / 10) - 100 \log(1 + (s / 10)^2) - s^2 / 2,$$
  satisfying $\sup_y \|\nabla^2 f(y)\|_{\mathrm{HS}}^2 \le 1$, and proves that at $x = 1000 v$ ($\|x\| = 1000$) one has $\langle \varphi_g(x), v \rangle \le -950$ and hence $\|\varphi_g(x)\| > \frac{1}{2}\|x\|$.
- **Repair**: `Papers.arxiv_2405_01441.norm_barbourCenteredSol_le` (`CenteredSteinTest.lean`) proves the sharp linear bound $\|\varphi_g(x)\| \le \|x\|$ (along with `norm_fderiv_barbourCenteredSol_le`, $\|D\varphi_g(x)\| \le \|x\|$), which suffices for all downstream gradient bounds on the second-order Stein matrix $V(x) = \|x\|^{-2} x \varphi_g(x)^T$ (`l2Norm_gradient_steinKernelMatrix_le` in `Stability.lean`, preserving the exact constant $\frac{5}{2}(1 + \frac{10}{\sqrt{3}}) < 20$ in Theorem 1).

---

### 5. Pointwise-at-Origin Third-Derivative Bound on $|\varphi_g(x)|$ (`main.tex:531`)

- **Source statement (`main.tex:531`, `arXiv:2405.01441v1`)**: Writes $|\varphi_g(x)| \le \frac{1}{2}\|\nabla^2 \varphi_f(0)\|_2 |x|^2 \le \frac{1}{2}|x|^2$, evaluating the second derivative $\nabla^2 \varphi_f$ only at the origin $0$ instead of taking the supremum along the segment $[0, x]$.
- **Counterexample theorem**: `Papers.arxiv_2405_01441.exists_counterexample_barbourCenteredSol_hessAtZero` (`CenteredSteinTest.lean`) constructs in every nontrivial finite-dimensional inner product space $E$ (with a unit vector $v$) the even smooth function $f(y) = \cos \langle v, y \rangle$ with $\sup_y \|\nabla^2 f(y)\|_{\mathrm{HS}}^2 \le 1$, for which $D^2 \varphi_f(0) = 0$ by parity while there exists $x \in E$ with $\varphi_g(x) \ne 0$, refuting $\|\varphi_g(x)\| \le \frac{1}{2}\|D^2 \varphi_f(0)\|_{\mathrm{op}} \|x\|^2$.
- **Repair**: `Papers.arxiv_2405_01441.norm_barbourCenteredSol_le_half_sq` (`CenteredSteinTest.lean`) proves the second inequality $\|\varphi_g(x)\| \le \frac{1}{2}\|x\|^2$ directly by integrating $t \mapsto D\varphi_g(t x) x$ on $[0, 1]$ using the global bound `norm_fderiv_barbourCenteredSol_le` ($\|D\varphi_g(y)\| \le \|y\|$, derived from the uniform second-derivative bound $\|D^2 \varphi_f(y)\| \le 1$ in `multilinearHsNorm_iteratedFDeriv_barbourSol_le`).
