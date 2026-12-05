# Formalization of `arXiv:2401.00171v1`

Lean 4 formalization of Fabio V. Difonzo and Sabrina F. Pellegrino, *"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards' Equation"* (`arXiv:2401.00171`, version `v1`).

## Formalization Notes

The notes below record mathematical clarifications, modeling conventions, and source discrepancies
identified while formalizing Fabio V. Difonzo and Sabrina F. Pellegrino, *Convergence Analysis of
a Spectral Numerical Method for a Peridynamic Formulation of Richards' Equation*
(`arXiv:2401.00171`, version `v1`).

### 1. Boundary conditions vs. Cauchy evolution of the nonlocal integral ODE (Section 2, Eq. (2.1))

In Eq. (2.1) (lines 152–159 of `richardsConvergence.tex`), the integro-differential system writes
an evolution equation on $z \in [-1, 1]$ together with three side conditions: an initial condition
$\theta(z, 0) = \theta^0(z)$ and two pointwise Dirichlet boundary conditions
$\theta(-1, t) = \theta_0(t)$ and $\theta(1, t) = \theta_Z(t)$.
Because the nonlocal peridynamic operator $\mathcal{L}(u)(z)$ in Eq. (2.2) is a bounded integral
operator on $L^2_w([-1, 1])$ and on $C([-1, 1], \mathbb{R})$ (without spatial derivatives),
prescribing $\theta(\cdot, 0) = \theta^0$ uniquely determines the evolution
$\partial_t \theta = \mathcal{L}(\theta) + S$ on all of $[-1, 1] \times [0, T]$ via the
Picard–Lindelöf theorem (`existsUnique_strongL2Solution`, `existsUnique_classicalRichardsSolution`).
In particular, $\theta(-1, t)$ and $\theta(1, t)$ are already determined by the Cauchy evolution
and cannot be independently prescribed on $[0, T]$ unless $\theta_0(t)$ and $\theta_Z(t)$ happen
to match the evolved boundary traces (or are enforced separately via volume/collocation constraints
in the discrete schemes). Accordingly, the continuous and semi-discrete analyses formalize the
Cauchy problem (`IsStrongL2Solution`, `IsSemiDiscreteSolution`).

### 2. Integration domain of Eq. (2.2) and `peridynamicOp` near the boundary

In Eqs. (2.1) and (2.2), the integral domain is written as $B_\delta(z)$ with kernel
$\varphi(z' - z) / |z' - z|$, while the distributed influence function Eq. (2.3) is supported on
$|z' - z| \ge 1 - \delta$ and Eq. (2.8) uses the Chebyshev convolution over $[-1, 1]$ with
normalized kernel $\mathbf{1}_{|x| \le 1}\overline{\varphi}_\delta(x)$ and
$\beta = \int_{-1}^1 \overline{\varphi}_\delta(z)\,\mathrm{d}z$. Notice that:
- Under Eq. (2.3), $\varphi_\delta(x) = \max(0, (|x| - 1 + \delta) / \delta)$ vanishes on
  $|x| < 1 - \delta$ and is supported on $1 - \delta \le |x| \le 1$ (not $|x| \le \delta$, unless
  $\delta = 1/2$ swaps inner/outer radii). Thus $B_1(z) \cap [-1, 1]$ is the actual support of the
  convolution kernel in Eq. (2.8) and in the proof of Lemma 3.2 (line 397 of
  `richardsConvergence.tex`, which writes $B_1(z)$).
- For $z \in (-1, 1)$ near the endpoints $\pm 1$, integrating over $z' \in [-1, 1] \cap B_1(z)$
  avoids evaluating $u(z')$ outside the spatial domain $[-1, 1]$, matching the four-term convolution
  decomposition in Eq. (2.8) (`peridynamicOp_eq_conv_decomp`).

### 3. Domain norm of Lemma 3.2

Lemma 3.2 (line 386) claims $\mathcal{L}(\theta_m^N) \in L^2_w([-1, 1])$ for the discrete iterate
$\theta_m^N$, and its proof (line 397) writes $\int_{-1}^1 (\mathcal{L}(\theta_m^N))^2\,\mathrm{d}z$
without the Chebyshev weight $w(z) = (1 - z^2)^{-1/2}$ and without stating a uniform $L^\infty([-1, 1])$
bound or continuity/polynomial hypothesis on $u$ (and uses Cauchy–Schwarz on a kernel
$\varphi_\delta(z' - z)/|z' - z|$ that is only bounded by $1$ on $[-1, 1]$ for $0 < \delta \le 1$,
whereas $K(u)$ and $h_m(u)$ only need to be bounded on the essential range of $u$). In
`Model.lean`:
- `memLp_peridynamicOp_measureT` states and proves Lemma 3.2 in the genuine weighted space
  `Lp ℝ 2 Polynomial.Chebyshev.measureT` ($L^2_w([-1, 1])$) under the natural hypotheses that
  `K, h_m` are locally Lipschitz and `u` is essentially measurable and essentially bounded on
  $[-1, 1]$ (with specializations `memLp_peridynamicOp_measureT_of_continuousOn` and
  `memLp_peridynamicOp_measureT_polynomial`).
- `memLp_peridynamicOp_of_boundedLipschitz` establishes the unconditional $L^2_w \to L^2_w$ mapping
  and global Lipschitz estimate (`exists_lipschitzWith_peridynamicOpL2`) when `(K, h_m)` are
  bounded and globally Lipschitz (`IsBoundedLipschitzConstitutive`).

### 4. Minor typos in the source text

- Line 248: `\overline{\varphi}_\delta(z) \udef \frac{\varphi_\delta(z)}{\norm{z}}` uses the norm
  macro `\norm{z}` for the 1D absolute value $|z|$.
- Line 282: `S_N = \text{span}\{T_k(z) \mid 0 \le z \le N\}` has `$0 \le z \le N$` as a typo for
  `$0 \le k \le N$`.
- Line 286: `P_N u(z) = \sum_{k=0}^N \bar{u}_k T_k(x) w_k` has two typos: the dummy variable `x`
  instead of `z`, and an extra factor `w_k` (in the continuous orthogonal projection onto $S_N$,
  $P_N u(z) = \sum_{k=0}^N \hat{u}_k T_k(z)$ with continuous Chebyshev coefficients, whereas the
  discrete Chebyshev weights $w_h$ from Eq. (2.7) are already summed inside $\bar{u}_k$).

### 5. Section 3 (Lemma 3.1, Eq. (3.3)): Counterexample to the $L^2_w$ maximum principle and purely diffusive repair

In Lemma 3.1, Eq. (3.3) (lines 364–369 of `richardsConvergence.tex`) states a pointwise upper bound
in terms of the $L^2_w([-1, 1])$ norm of the source $S$ for the full gravity-driven peridynamic
Richards operator of Eq. (2.2):
$$\theta(z, t) \le e^{t/2} \|S\|_{L^2_w([-1, 1])} + \max\left\{\sup_{z \in (-1, 1)} \theta^0(z),\, \sup_{t \in (0, T]} \theta_0(t),\, \sup_{t \in (0, T]} \theta_Z(t)\right\}.$$
As established in `not_forall_maxPrinciple_L2w` (`MaximumPrinciple.lean`), Eq. (3.3) fails in
general: using a concrete $C^1$ concentrated bump source $S$ with $S(0) = 10$ and
$\|S\|_{L^2_w([-1, 1])} \le 1$, together with $K \equiv 1/100$, $h_m = \arctan$, and
$\theta^0 \equiv 0$, the classical solution satisfies
$\theta(0, 1) \ge 9.8 > e^{1/2}\|S\|_{L^2_w([-1, 1])} + 3/25$, violating Eq. (3.3) because a
localized forcing term can be large pointwise while having small $L^2_w$ norm (and the gravity flux
is additionally non-diffusive).
For the purely diffusive peridynamic operator `peridynamicDiffusiveOp` (dropping the gravity term,
matching Huang–Duan–Wu 2019), the repaired $L^\infty$ maximum principle holds unconditionally with
$\|S\|_\infty$ in place of $\|S\|_{L^2_w}$ (`maxPrinciple_diffusive_Linfty`,
`maxPrinciple_diffusive_exp_Linfty`), while under bounded gravity $0 \le K \le K_{\max}$, solutions
satisfy the uniform $L^\infty$ a priori bound
$\sup_{[-1,1]} \theta(\cdot, t) \le \sup_{[-1,1]} \theta^0 + t(2 K_{\max} + \|S\|_\infty)$
(`uniformBound_gravity_Linfty`).

### 6. Section 2 (Lemma 2.2, Eq. (2.15) & Theorem 2.3, Eq. (2.16)): Spectral Sobolev norm, non-symmetry of $\mathcal{L}$, and regularity hypotheses

Several adjustments are made in formalizing Lemma 2.2 and Theorem 2.3 (`SemiDiscrete.lean`):
- **Chebyshev–Fourier spectral Sobolev norm**: Lemma 2.2 (`spectralSobolevNorm_sub_chebyshevProjector_le`)
  and Theorem 2.3 (`semiDiscrete_l2_convergence_rate`, `semiDiscrete_spectralH1_convergence_rate`)
  are formalized using the Chebyshev–Fourier spectral Sobolev norm `spectralSobolevNorm`
  ($\|u\|_{H^s_w}^2 = \sum_{k=0}^\infty (1 + k^2)^s \hat{u}_k^2$, defined for all real $s \ge 0$).
  Equivalence between `spectralSobolevNorm` and the classical weak-derivative weighted Sobolev
  space $H^s_w([-1, 1])$ is not formalized (note that for $\mu \ge 1$, the sharp exponent
  $N^{-(s-\mu)}$ in Eq. (2.15) holds directly in the spectral norm).
- **Non-symmetry and spatial dependence of $K(u)$**: In the proof of Theorem 2.3 (lines 321–334 of
  `richardsConvergence.tex`), the source expands
  $\langle \mathcal{L}(\theta) - \mathcal{L}(\theta^N), e_N \rangle_{L^2_w}$ by pulling $K(u)$
  outside the spatial convolution. Because $K(\theta(z'))$ depends on the integration variable $z'$
  and the Chebyshev weight $w(z) = (1 - z^2)^{-1/2}$ is non-constant, $\mathcal{L}$ is nonlinear
  and non-symmetric in $L^2_w([-1, 1])$. The formalization repairs this argument by combining the
  global $L^2_w$ Lipschitz bound for $\mathcal{L}$ (`exists_lipschitzWith_peridynamicOpL2`) with
  Grönwall's inequality.
- **Explicit regularity hypotheses `hS_reg` and `hL_reg`**: In
  `semiDiscrete_spectralH1_convergence_rate` (Theorem 2.3, Eq. (2.16)), the formalization assumes
  explicit spectral Sobolev regularity bounds `hS_reg` (on $S$) and `hL_reg` (on
  $\mathcal{L}(\theta(t))$ in $H^s_w$, uniformly bounded by $M_s$), since preserving high-order
  regularity under the peridynamic operator $\mathcal{L}$ for $s \ge 2$ is non-trivial due to the
  kernel support cutoff at $|x| = 1$.

### 7. Section 3 (Lemmas 3.3–3.5 & Theorem 3.6): Time-step restrictions, repaired stability/uniqueness, and direct Grönwall convergence

In formalizing the fully-discrete backward-Euler spectral scheme of Eq. (3.2) (`FullyDiscrete.lean`
and `Convergence.lean`):
- **Time-step condition $\Delta t \le 1/2$ in Lemmas 3.3 and 3.5**: The discrete energy stability
  estimate `fullyDiscrete_stability` (Lemma 3.3, Eq. (3.4)) repairs the source proof (which omitted
  a square on $\|\theta^N_0\|_{L^2_w}$ and omitted discrete Grönwall) by telescoping and applying
  discrete Grönwall under the mild time-step hypothesis `timeStep T N_T ≤ 1 / 2`. The same
  `timeStep T N_T ≤ 1 / 2` hypothesis carries over to the uniform discrete time-derivative bound
  `piecewiseLinearDeriv_l2_bound` (Lemma 3.5, Eq. (3.11)), which also repairs the unweighted
  inequality in the source proof.
- **Backward-Euler contraction condition in Lemma 3.4**: In Eq. (3.8), the source refers to the
  nonlinear operator $G(\theta^N_n, \varphi^N)$ as a bilinear form and asserts coercivity without a
  time-step restriction. Because $\mathcal{L}$ is globally Lipschitz rather than dissipative, the
  formalization proves strong monotonicity with constant $\Delta t^{-1} - L_{\mathcal{L}}$ and
  existence/uniqueness of the implicit step (`existsUnique_fullyDiscreteStep`,
  `existsUnique_fullyDiscreteScheme`, Lemma 3.4) via Banach contraction under the CFL-type
  restriction $\Delta t \cdot L_{\mathcal{L}} < 1$.
- **Direct Grönwall convergence in Theorem 3.6**: Global $L^2_w$ Lipschitz continuity of
  $\mathcal{L}$ yields direct Grönwall convergence of the full sequence
  (`fullyDiscrete_nodal_error_bound` and `fullyDiscrete_convergence`, Theorem 3.6, Eq. (3.12)) to
  the unique strong $L^2_w$ solution without passing to a subsequence via Aubin–Lions compactness.

### 8. Global `IsBoundedLipschitzConstitutive` clamping across Sections 2–4

Across the continuous, semi-discrete, and fully-discrete analyses (Sections 2–4), well-posedness,
stability, and convergence are established under the global typeclass hypothesis
`IsBoundedLipschitzConstitutive K h_m`, which requires the hydraulic conductivity $K$ and matric
head $h_m$ to be globally bounded and globally Lipschitz on $\mathbb{R}$. For the Van
Genuchten–Mualem constitutive laws in Section 4 (`VanGenuchten.lean`), the physical retention
inverse $h_m(\theta)$ diverges as $\theta \to \theta_r^+$ or $\theta \to \theta_S^-$, so the
formalization uses clamped regularizations (`vanGenuchtenHeadClamped`, `vanGenuchtenKClamped`,
verified in `isBoundedLipschitzConstitutive_vanGenuchtenClamped`) to instantiate the fully-discrete
theory on Example 4.1 (`vanGenuchten_haverkamp_fullyDiscrete_wellPosed`).

## Source & Attribution

- **Title**: *Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards' Equation*
- **Author(s)**: Fabio V. Difonzo, Sabrina F. Pellegrino
- **Copyright**: Copyright © 2023 Fabio V. Difonzo, Sabrina F. Pellegrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00171 (`arXiv:2401.00171`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The formalization establishes the complete analytical and numerical convergence theory of the 1D nonlocal peridynamic Richards equation on $[-1, 1] \times [0, T]$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous Peridynamic Formulation (`Papers.arxiv_2401_00171.Model`)**:
   - Distributed and normalized influence functions $\varphi_\delta(z)$, $\overline{\varphi}_\delta(z)$, peridynamic kernel, and exact analytical evaluation $\beta_\delta = \int_{-1}^1 \overline{\varphi}_\delta(z)\,\mathrm{d}z = 2 - \frac{2(1-\delta)}{\delta}\ln\frac{1}{1-\delta}$ (`distributedInfluence`, `normalizedInfluence`, `peridynamicKernel`, `betaConst`, `betaConst_eq`).
   - Affine change of variables between soil depth $[0, Z]$ and the Chebyshev reference interval $[-1, 1]$ (`affineIntervalHomeomorph`, `soilDepthToUnit`, Remark 2.1).
   - Peridynamic Richards operator $\mathcal{L}(u)$ (Eq. (2.2)) and its four-term Chebyshev convolution decomposition (`peridynamicOp`, `peridynamicOp_eq_conv_decomp`, Eq. (2.8)).
   - Weighted $L^2_w([-1, 1])$ mapping (`memLp_peridynamicOp_measureT`, Lemma 3.2), operator norm and global Lipschitz bounds under bounded Lipschitz constitutive laws (`peridynamicOpL2`, `exists_norm_peridynamicOpL2_le`, `exists_lipschitzWith_peridynamicOpL2`), and Picard–Lindelöf existence and uniqueness in both $L^2_w([-1, 1])$ and $C([-1, 1], \mathbb{R})$ (`existsUnique_strongL2Solution`, `existsUnique_classicalRichardsSolution`).
2. **Maximum Principle & Gravity $L^\infty$ Bound (`Papers.arxiv_2401_00171.MaximumPrinciple`)**:
   - Explicit counterexample showing that the unmodified $L^2_w$ maximum principle (Lemma 3.1, Eq. (3.3)) fails (`not_forall_maxPrinciple_L2w`).
   - Repaired maximum principle for the purely diffusive peridynamic operator (`peridynamicDiffusiveOp`, `maxPrinciple_diffusive_Linfty`, `maxPrinciple_diffusive_exp_Linfty`) and uniform $L^\infty$ a priori bound under bounded gravity (`uniformBound_gravity_Linfty`).
3. **Van Genuchten–Mualem Constitutive Laws & Benchmarks (`Papers.arxiv_2401_00171.VanGenuchten`)**:
   - Hydraulic retention and conductivity curves $\theta(h_m)$, $K(h_m)$, $h_m(\theta)$ and their clamped regularizations (`vanGenuchtenTheta`, `vanGenuchtenK`, `vanGenuchtenHead`, `vanGenuchtenHeadClamped`, `vanGenuchtenKClamped`, `isBoundedLipschitzConstitutive_vanGenuchtenClamped`).
   - Haverkamp sand (Example 4.1, `ex1*`, including non-differentiability of the piecewise-linear initial profile at $z = 15$ in `not_differentiableAt_ex1InitDepth_fifteen`) and Hills Berino loamy fine sand (Example 4.2, `ex2*`, including $C^\infty$ smoothness and periodicity in `contDiff_ex2InitDepth`, `periodic_ex2InitDepth`).
4. **Semi-Discrete Chebyshev Spectral Method (`Papers.arxiv_2401_00171.SemiDiscrete`)**:
   - Spectral Sobolev norm $H^s_w([-1, 1])$ and $O(N^{\mu - s})$ projection error estimate (`spectralSobolevNorm`, `spectralSobolevNorm_sub_chebyshevProjector_le`, Lemma 2.2, Eq. (2.15)).
   - Well-posedness of the semi-discrete Chebyshev–Galerkin ODE system (`IsSemiDiscreteSolution`, `existsUnique_semiDiscreteSolution`) and spectral convergence rates in $L^2_w$ and $H^\mu_w$ (`semiDiscrete_l2_convergence_rate`, `semiDiscrete_spectralH1_convergence_rate`, Theorem 2.3, Eq. (2.16)).
5. **Fully-Discrete Backward-Euler Spectral Scheme (`Papers.arxiv_2401_00171.FullyDiscrete`)**:
   - Semilinear weak formulation (Eqs. (3.7)–(3.8)), strong monotonicity, and Banach-contraction existence and uniqueness (`fullyDiscreteWeakForm`, `isFullyDiscreteScheme_step_iff_weak`, `fullyDiscreteWeakForm_stronglyMonotone`, `existsUnique_fullyDiscreteStep`, `existsUnique_fullyDiscreteScheme`, Lemma 3.4).
   - Uniform a priori $L^2_w$ energy stability (`fullyDiscrete_stability`, Lemma 3.3, Eq. (3.4)), uniform $L^2(0, T; L^2_w)$ bound on the discrete time derivative (`piecewiseLinearDeriv_l2_bound`, Lemma 3.5, Eq. (3.11)), and nodal Grönwall error bound (`fullyDiscrete_nodal_error_bound`).
6. **Main Convergence Theorem & Haverkamp Instantiation (`Papers.arxiv_2401_00171.Convergence`)**:
   - Strong convergence in $L^2(0, T; L^2_w([-1, 1]))$ and $L^2(0, T; L^q_w([-1, 1]))$ ($1 \le q \le 2$), weak convergence in $L^2(0, T; L^2_w([-1, 1]))$, and strong/weak convergence of $\partial_t \theta^N_{\Delta t} \to \partial_t \theta = \mathcal{L}(\theta) + S$ (`fullyDiscrete_convergence`, Theorem 3.6, Eq. (3.12)).
   - End-to-end instantiation on Example 4.1 (`vanGenuchten_haverkamp_fullyDiscrete_wellPosed`).

## Reusable Library Contributions (`PaperLib`)

- `PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.LobattoTransform`: Chebyshev–Gauss–Lobatto quadrature weights, discrete norms, discrete Chebyshev coefficients, interpolation polynomials, and exactness identities.
- `PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.WeightedSobolev`: orthogonal Chebyshev projector $P_N$ on $L^2_w([-1, 1])$, Pythagorean norm identity, convergence on $L^2_w$ and uniform convergence on compact sets, $L^2_w \hookrightarrow L^q_w$ ($1 \le q \le 2$) continuous embeddings (`lpTwoToLqMeasureT`), and weighted Chebyshev–Sobolev spaces $H^m_w([-1, 1])$.

## Verification

- **Source version**: `arXiv:2401.00171v1` (`richardsConvergence.tex`).
- **Axioms**: Every theorem in `Papers.arxiv_2401_00171` and `PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.*` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: See `## Formalization Notes` for mathematical clarifications and repairs identified during formalization.
