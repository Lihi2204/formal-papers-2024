# Formalization of Maxim N. Demchenko, `arXiv:2410.20093v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Maxim N. Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic equation*, `arXiv:2410.20093v1` (`main.tex`).

### 1. Singular Behavior Near $r = 0$ in Lemma 4 (Eq. (25))

- **Location**: Section 4, Lemma 4, Eq. (25) (`main.tex` lines 674–682, and the induction step at lines 694–707).
- **Statement in `arXiv:2410.20093v1`**: Under the hypotheses that $f \in C^\infty(\mathbb{R})$ satisfies $f(\pm\infty) = 0$ and $|\partial^k f(p)| \le C_k (1 + |p|)^{-k-\varepsilon}$ for all $k \ge 1$ ($0 < \varepsilon < 1$), Eq. (25) states globally on $\mathbb{R} \setminus \{0\}$ that
  $$|\partial^k V(r)| \le C_{\ell, k} |r|^{-\ell}, \qquad \ell, k \ge 0.$$
  In particular, setting $\ell = 0$ asserts that $V$ and all its derivatives $\partial^k V$ are bounded near $r = 0$.
- **Why this fails near $r = 0$**: The proof in lines 684–693 applies Lemma 3 (Eq. (23)) with $k = 1$ to $\partial^\ell f$ to obtain $|V(r)| \le C_\ell |r|^{-\ell - 1 + \varepsilon}$, which yields rapid decay as $|r| \to \infty$ (since $\ell \ge 0$ is arbitrary) but blows up like $|r|^{-1+\varepsilon}$ as $r \to 0$ when $\ell = 0$. Similarly, for $k \ge 1$, the $k$-th derivative $\partial^k V(r)$ has singular behavior $O(|r|^{-k - 1 + \varepsilon})$ as $r \to 0$, and the induction step at lines 697–706 assumes Eq. (25) at $\ell = 0$ for $\partial(p f(p))$.
- **Formal Counterexample**: `Papers.arxiv_2410_20093.not_lemma_V_eps_high_order_decay_near_zero` in `Papers/arxiv_2410_20093/AuxiliaryCounterexample.lean` constructs an explicit smooth function `counterexampleDecayFun ε` ($0 < \varepsilon < 1$) satisfying all hypotheses of Lemma 4 whose inverse Fourier transform $V(r)$ diverges as $r \to 0^+$ faster than any constant bound ($|V(r)| \to +\infty$ as $r \to 0^+$, violating Eq. (25) at $k = 0, \ell = 0$).
- **Formalization**: `Papers.arxiv_2410_20093.lemma_V_eps_high_order_decay` in `Papers/arxiv_2410_20093/AuxiliaryDecay.lean` proves the sharp bound holding for all $r \ne 0$ and all $\ell, k \ge 0$:
  $$\|\partial^k V(r)\| \le \frac{C_{\ell, k}}{|r|^{k + 1 - \varepsilon} (1 + |r|)^\ell}, \qquad r \ne 0.$$
  This recovers Eq. (25) away from the origin (e.g., on $|r| \ge r_0 > 0$) while capturing the exact $|r|^{-k-1+\varepsilon}$ singularity at $r = 0$, and suffices without change for Lemma 5 (Eq. (26)), Theorem 1, and Theorem 2.

## Source & Attribution

- **Title**: *Existence of a solution to the scattering problem for the ultrahyperbolic equation*
- **Author(s)**: Maxim N. Demchenko
- **Copyright**: Copyright © 2024 Maxim N. Demchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20093 (`arXiv:2410.20093v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all definitions, auxiliary lemmas, stationary-phase expansions, direct and inverse scattering theorems, and specialization remarks in Maxim N. Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic equation*, `arXiv:2410.20093v1` (`main.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Ultrahyperbolic equation & scattering asymptotics** (`Defs.lean`): the ultrahyperbolic operator $(\Delta_y - \Delta_x) u = 0$ on $\mathbb{R}^d \times \mathbb{R}^n$ (`ultrahyperbolicOp`, `IsSmoothUltrahyperbolicSolution`), ray scattering asymptotics $u(s\theta, (s+p)\omega) = s^{-(N/2-1)} f(\theta, \omega, p) + O(s^{-(N/2-1+\varepsilon)})$ as $s \to +\infty$ (`HasScatteringAsymptotics`), uniqueness of the scattering amplitude (`HasScatteringAsymptotics.unique`), cone-supported spectral representation `coneSolution`, scattering spectrum `coneScatteringSpectrum`, and scattering amplitude `coneScatteringAmplitude`.
- **1D inverse Fourier decay & regularity** (`AuxiliaryLemmas.lean`, `AuxiliaryDecay.lean`, `AuxiliaryCounterexample.lean`): Lemmas 1–5 (`lemma_Ceps`, `lemma_V_eps`, `lemma_V_eps_high_order`, `lemma_V_eps_high_order_decay`, `lemma_V_eps_high_order_final`), together with a formal disproof of the unguarded near-zero bound in Lemma 4 (`not_lemma_V_eps_high_order_decay_near_zero`; see `## Formalization Notes`) and its adjusted formulation `lemma_V_eps_high_order_decay`.
- **Cone profile reconstruction & Hilbert symmetry** (`ConeProfileSmoothness.lean`, `ConeProfileDecay.lean`, `HilbertFourier.lean`, `ConeScattering.lean`, `ConeSolution.lean`): smoothness and rapid decay of the reconstructed cone profile `coneProfileOfScattering` (Eq. (15)), iterated Hilbert transform multiplier identity `(H^m (ℱ V))(p) = ℱ((-i sgn r)^m V)(p)`, smoothness of `coneSolution A`, $L^q$ integrability (`memLp_coneScatteringAmplitude`), and antipodal Hilbert symmetry (`coneScatteringAmplitude_neg_eq`).
- **Stationary phase on $S^{d-1} \times S^{n-1}$** (`OscillatoryGaussian.lean`, `SingleSpherePhase.lean`, `TwoSpherePhase.lean`, `StationaryPhase.lean`): 1D oscillatory Gaussian stationary phase, single-sphere critical-point expansion at $\zeta = \pm\theta$, product-sphere critical-point expansion at $(\pm\theta, \pm\omega)$, and radial $r$-integration yielding `coneSolution_hasScatteringAsymptotics`.
- **Main theorems & non-degenerate witness** (`ScatteringProblem.lean`):
  - Theorem 2: `Papers.arxiv_2410_20093.thm_U_class`
  - Theorem 1: `Papers.arxiv_2410_20093.thm_exist`
  - 3D wave equation specialization ($d = 3, n = 1$): `Papers.arxiv_2410_20093.antipodal_hilbert_iff_wave3d`
  - Concrete non-degenerate analytic witness ($d = 2, n = 2$, $0 < \varepsilon \le 1/2$): `Papers.arxiv_2410_20093.nondegenerate_scattering_witness`

## Module Map

- `Papers/arxiv_2410_20093.lean`: Root export module re-exporting all submodules.
- `Papers/arxiv_2410_20093/Defs.lean`: Core definitions, differential operators on spheres and Euclidean spaces, 1D/spacetime Fourier transforms, iterated Hilbert transform, cone solutions, and scattering amplitudes.
- `Papers/arxiv_2410_20093/AuxiliaryLemmas.lean`: Lemmas 1–3.
- `Papers/arxiv_2410_20093/AuxiliaryDecay.lean`: Amended Lemma 4 (Eq. (25)) and Lemma 5 (Eq. (26)).
- `Papers/arxiv_2410_20093/AuxiliaryCounterexample.lean`: Explicit counterexample (`not_lemma_V_eps_high_order_decay_near_zero`) refuting the unguarded near-zero estimate in Lemma 4.
- `Papers/arxiv_2410_20093/ConeProfileSmoothness.lean`: Smoothness of the reconstructed cone profile `coneProfileOfScattering` on $(\mathbb{R}^d \setminus \{0\}) \times (\mathbb{R}^n \setminus \{0\}) \times (0, \infty)$.
- `Papers/arxiv_2410_20093/ConeProfileDecay.lean`: Mixed radial-spherical rapid-decay bounds (Eq. (8)) for `coneProfileOfScattering`.
- `Papers/arxiv_2410_20093/HilbertFourier.lean`: Iterated Hilbert transform on 1D Fourier transforms and uniqueness of regular inverse Fourier transforms.
- `Papers/arxiv_2410_20093/ConeSolution.lean`: Smoothness of `coneSolution A` and proof that it solves $(\Delta_y - \Delta_x) u = 0$.
- `Papers/arxiv_2410_20093/ConeScattering.lean`: Smoothness, $L^q$ membership (Eq. (11)), and antipodal Hilbert symmetry (Eq. (6)) of `coneScatteringAmplitude A`.
- `Papers/arxiv_2410_20093/OscillatoryGaussian.lean`: 1D oscillatory Gaussian stationary-phase expansion on $[0, \infty)$.
- `Papers/arxiv_2410_20093/SingleSpherePhase.lean`: Single-sphere stationary-phase expansion around $\zeta = \pm\theta$.
- `Papers/arxiv_2410_20093/TwoSpherePhase.lean`: Product-sphere stationary-phase expansion around the four critical points $(\pm\theta, \pm\omega)$ on $S^{d-1} \times S^{n-1}$.
- `Papers/arxiv_2410_20093/StationaryPhase.lean`: Radial integration of the two-sphere stationary-phase expansion establishing `HasScatteringAsymptotics`.
- `Papers/arxiv_2410_20093/ScatteringProblem.lean`: Main theorems `thm_U_class` (Theorem 2), `thm_exist` (Theorem 1), `antipodal_hilbert_iff_wave3d`, and `nondegenerate_scattering_witness`.
- `## Formalization Notes`: Formalization note for Lemma 4 (Eq. (25)).
