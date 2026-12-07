# Formalization of `arXiv:2410.20570v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michele Benzi, Daniele La Pegna, and Paolo Maria Mariano,
*"Spectra and pseudospectra in the evaluation of material stability in phase field schemes"*
(`arXiv:2410.20570v3`), proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Spectra and pseudospectra in the evaluation of material stability in phase field schemes*
- **Author(s)**: Michele Benzi, Daniele La Pegna, Paolo Maria Mariano
- **Copyright**: Copyright © 2024 Michele Benzi, Daniele La Pegna, Paolo Maria Mariano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20570 (`arXiv:2410.20570v3`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem in `Papers/arxiv_2410_20570/` and in the two supporting reusable matrix-analysis
  modules (`PaperLib/Analysis/Matrix/NormalityDistance.lean` and
  `PaperLib/Analysis/Matrix/TransientGrowth/PseudospectrumTopology.lean`) is proved completely
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- All continuum mechanics, balance-law, constitutive, standing-wave, pseudospectral, non-normality,
  and icosahedral Al-Pd-Mn quasicrystal claims across Sections 2–8 of `MB_DLP_PMM.tex`
  (`arXiv:2410.20570v3`) are formalized in `namespace Papers.arxiv_2410_20570` on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- Seven verified mathematical discrepancies in `arXiv:2410.20570v3` are formally disproved by
  explicit counterexamples and accompanied by sharp repaired theorems; see
  [Formalization Notes](#formalization-notes) for details.
- Where Section 7 of the preprint displays numerical plots generated with Wright's `eigtool` or
  400-sample random structured-perturbation ensembles, the formalization establishes rigorous
  analytical theorems covering all reported stability thresholds across Tables 1–6 (exact Table 1
  stiffness eigenvalues, Table 2 conservative thresholds and $k_0 \to 0^+ / +\infty$ limits, and
  explicit real-eigenvalue interval enclosures plus non-real half-plane and spectral-radius bounds
  for Tables 3–6), non-normality measures, complex pseudospectrum containment/crossing regions, and
  structured perturbation instabilities.

## Module Map

### Supporting Reusable Matrix Analysis (`PaperLib/`)

- `PaperLib/Analysis/Matrix/NormalityDistance.lean`: Schur-based Henrici Frobenius departure
  from normality $\Delta_{\mathrm{F}}(A)$, Frobenius distance to normal matrices
  $\mathrm{dist}_{\mathrm{F}}(A, \mathfrak{K})$, Elsner–Paardekooper / László bounds, and
  scale-invariant $2$-norm self-commutator departure $\mathrm{dep}^c(A)$.
- `PaperLib/Analysis/Matrix/TransientGrowth/PseudospectrumTopology.lean`: openness, boundedness,
  nonemptiness, Trefethen–Embree connected-component count bound, algebraic symmetries (conjugate
  transpose, block-diagonal union, scalar shift, scaling), and normal-matrix union-of-balls
  characterization for $\sigma_\varepsilon(A)$.

### Paper Formalization (`Papers/arxiv_2410_20570/`)

- `Papers/arxiv_2410_20570.lean`: top-level umbrella module re-exporting all eleven leaf modules.
- `Papers/arxiv_2410_20570/Defs.lean`: shared definitions for continuum kinematics, elastic-phason
  moduli, $6 \times 6$ and $9 \times 9$ standing-wave matrices, and structured perturbations.
- `Papers/arxiv_2410_20570/KinematicsBalance.lean`: Sections 2–3 — small-strain kinematics,
  $\mathrm{SO}(3)$ observer transformations (with Note 1 counterexample and repair),
  external power invariance, and integral-to-pointwise macroscopic/microstructural balance laws.
- `Papers/arxiv_2410_20570/Constitutive.lean`: Section 4 — mechanical dissipation inequality,
  Coleman–Noll constitutive relations, quadratic free-energy positivity (with Note 2
  counterexamples and exact iff repairs), and linearized coupled PDEs.
- `Papers/arxiv_2410_20570/WaveSystems.lean`: Section 5 — standing-wave reduction for no
  self-action, conservative self-action (with Note 3 counterexample and exact stability
  criterion), purely dissipative self-action, complete self-action, and non-normality of the
  resulting evolution matrices.
- `Papers/arxiv_2410_20570/StructuredPseudospectra.lean`: Sections 6 and 8 — spectral stability vs.
  exponentially amplified modes, eigenvector condition number $\kappa_2(V)$, commutator and Henrici
  departures, three equivalent definitions and properties of $\sigma_\varepsilon(A)$, structured
  pseudospectrum $\sigma_\varepsilon^{\mathrm{Str}}(A)$ hierarchy, and exact constitutive
  perturbation $2$-norm formulas.
- `Papers/arxiv_2410_20570/QuasicrystalBlockReduction.lean`: Section 7 — explicit orthogonal frame
  unitarily block-diagonalizing the $9 \times 9$ wave-diffusion matrix into one longitudinal and
  two identical transverse $3 \times 3$ modal blocks.
- `Papers/arxiv_2410_20570/QuasicrystalRouthHurwitz.lean`: cubic Routh–Hurwitz criterion,
  viscosity-independent $9 \times 9$ stability thresholds, $\phi \to +\infty$ spectral-abscissa
  convergence, and Vieta spectral-radius lower bounds.
- `Papers/arxiv_2410_20570/QuasicrystalBenchmarks.lean`: Section 7 — SI Al-Pd-Mn parameters,
  exact stability thresholds across Tables 1–6 (Table 1 stiffness eigenvalues, Table 2 thresholds and
  simple-body $k_0 \to +\infty$ limit, and Tables 3–6 real-eigenvalue enclosures and half-plane
  bounds), plus formal disproofs/repairs for Notes 4 and 5.
- `Papers/arxiv_2410_20570/QuasicrystalPseudospectra.lean`: Section 7 — modal adjugate resolvent
  bounds, complex pseudospectrum containment for $\varepsilon \le 10^{-8}$ and Note 6
  crossing at $\varepsilon = 10^{-6}$, complete-regime containment at $\varepsilon \le 10^{-5}$,
  exact pure-$E_3$ structured destabilization threshold, $5\%$-$\chi$ structured instability while
  Hurwitz stable, and Note 7 literal-definition witness.
- `Papers/arxiv_2410_20570/QuasicrystalNonNormality.lean`: Section 7 — uniform quantitative bounds
  on $\Delta_{\mathrm{F}}(A) \in [4.584 \times 10^7, 4.586 \times 10^7]$,
  $\mathrm{dist}_{\mathrm{F}}(A, \mathfrak{K}) \in [1.52 \times 10^7, 4.48 \times 10^7]$, and
  $\mathrm{dep}^c(A) \in [0.999999, 1]$.
- `Papers/arxiv_2410_20570/QuasicrystalConditioning.lean`: Section 7 — universal eigenvector
  condition number lower bound $\kappa_2(V) \ge 6470$ across the Sections 7.3–7.4 parameter range
  and explicit unit-column eigenbasis witness at $\chi = 0.1\ \mathrm{GPa}$, $\phi = 19$ achieving
  $6490 \le \kappa_2(V) \le 6505$.

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`MB_DLP_PMM.tex` (`arXiv:2410.20570v3`) of Michele Benzi, Daniele
La Pegna, and Paolo Maria Mariano, *"Spectra and pseudospectra in the evaluation of material
stability in phase field schemes"*. Every item below is accompanied by a formal counterexample and
sharp repair proved under standard Lean axioms in `Papers/arxiv_2410_20570/`.

---

### Note 1 — Missing rotation factor in the observer-transformed phase rate (`MB_DLP_PMM.tex:236`)

- **Source statement** (`MB_DLP_PMM.tex`, line 236, Section 3.1): Under a relative observer rotation
  $\nu'(t) = Q(t)\nu(t)$ with $Q(t) \in \mathrm{SO}(3)$, the text writes
  $\dot{\nu}' = \dot{\nu} + \dot{Q}\nu$.
- **Mathematical discrepancy**: By the product rule, differentiating $\nu'(t) = Q(t)\nu(t)$ yields
  $\dot{\nu}' = Q\dot{\nu} + \dot{Q}\nu$; omitting the factor $Q$ on $\dot{\nu}$ fails whenever
  $Q(t) \neq I$ and $\dot{\nu}(t) \neq 0$, and is inconsistent with the pulled-back rate
  $\dot{\nu}^\diamond = Q^\top \dot{\nu}' = \dot{\nu} + q \times \nu$ written on lines 237–239.
- **Formal counterexample**:
  `Papers.arxiv_2410_20570.observer_phase_rate_source_typo_counterexample` in
  `Papers/arxiv_2410_20570/KinematicsBalance.lean` constructs a smooth trajectory
  $Q : \mathbb{R} \to \mathrm{SO}(3)$ with $\dot{Q}(0) \neq 0$ and smooth $\nu : \mathbb{R} \to
  \mathbb{R}^3$ for which $\left.\frac{\mathrm{d}}{\mathrm{d}s}(Q(s)\nu(s))\right|_{s=0} \neq
  \dot{\nu}(0) + \dot{Q}(0)\nu(0)$.
- **Repair**: `Papers.arxiv_2410_20570.deriv_observerPhase` proves the exact identity
  $\dot{\nu}' = Q\dot{\nu} + \dot{Q}\nu$, from which the pulled-back rate
  $\dot{\nu}^\diamond = \dot{\nu} + q \times \nu$ follows cleanly.

---

### Note 2 — One-sided coupling inequalities and missing bulk-modulus bound for quadratic free energy (`MB_DLP_PMM.tex:425`)

- **Source statement** (`MB_DLP_PMM.tex`, line 425, Section 4): To ensure that the linearized
  quadratic free energy $\psi(\nabla u, \nu, \nabla \nu)$ is non-negative definite, the text lists
  $\mu > 0$, $k_2 > 0$, $2k_2 + 3k_1 > 0$, $k_2' > 0$, $k_3' < 2\sqrt{\mu k_2}$,
  $3k_3 + k_3' < \sqrt{(2\mu + 3\lambda)(2k_2 + 3k_1)}$, and $k_0 \ge 0$.
- **Mathematical discrepancy**: Because $k_3'$ and $3k_3 + k_3'$ can be negative, one-sided upper
  bounds allow arbitrarily negative coupling constants that make the shear or volumetric quadratic
  forms strictly negative. In addition, $2\mu + 3\lambda > 0$ (or $\ge 0$) is required so the
  elastic bulk modulus is non-negative.
- **Formal counterexamples**:
  `Papers.arxiv_2410_20570.quadraticFreeEnergy_sourceInequalities_counterexample_shear` and
  `Papers.arxiv_2410_20570.quadraticFreeEnergy_sourceInequalities_counterexample_bulk` in
  `Papers/arxiv_2410_20570/Constitutive.lean` exhibit smooth fields $(u, \nu)$ and moduli
  satisfying all literal inequalities of line 425 (as well as $\lambda > 0$, $k_0 > 0$) with
  $\psi(\nabla u(0), \nu(0), \nabla \nu(0)) = -2 < 0$ (shear) and $-3 < 0$ (volumetric).
- **Repair**: Replacing the one-sided bounds by $|k_3'| \le 2\sqrt{\mu k_2}$,
  $|3k_3 + k_3'| \le \sqrt{(2\mu + 3\lambda)(2k_2 + 3k_1)}$, and $2\mu + 3\lambda \ge 0$
  (`IsPositiveSemidefiniteModuli`, and strict inequalities in `IsStrictlyPositiveModuli`) gives
  necessary and sufficient non-negative definiteness (`quadraticFreeEnergy_nonneg_iff`) and strict
  positive definiteness (`quadraticFreeEnergy_pos_of_strict` in `Constitutive.lean`).

---

### Note 3 — Sign slip in the conservative stiffness stability criterion (`MB_DLP_PMM.tex:592`)

- **Source statement** (`MB_DLP_PMM.tex`, line 592, Section 5.2): For the $6 \times 6$
  conservative standing-wave matrix $A = \begin{bmatrix} 0 & I \\ \mathbb{K} & 0 \end{bmatrix}$
  with the symmetric conservative effective stiffness matrix $\mathbb{K}$ defined in Section 5.2,
  the text states: *"if $\mathbb{K}$ is either indefinite or negative definite, the system is
  unstable."*
- **Mathematical discrepancy**: The eigenvalues of $A$ satisfy $\lambda^2 \in \sigma(\mathbb{K})$.
  When $\mathbb{K}$ is negative definite ($-\mathbb{K} \succ 0$), all eigenvalues of $A$ are
  distinct purely imaginary pairs $\pm i\omega_j$ ($\omega_j > 0$), $A$ is diagonalizable over
  $\mathbb{C}$, and the evolution group $e^{tA}$ is uniformly bounded for all $t \in \mathbb{R}$
  (neutral/Lyapunov stability). Instability arises when $\mathbb{K}$ is indefinite or **positive**
  definite (i.e., has a positive eigenvalue).
- **Formal counterexample**:
  `Papers.arxiv_2410_20570.conservative_negDef_stable_counterexample` in
  `Papers/arxiv_2410_20570/WaveSystems.lean` verifies on the GPa-normalized Al-Pd-Mn conservative
  stiffness matrix ($K = 10^{-9} K_{\mathrm{SI}}$, using GPa numerical moduli with $k_0 = 1$,
  $\chi = 0.1$, $k = 1$, and $\rho = 5100$, a positive scalar multiple that preserves definiteness,
  pure-imaginary spectrum, diagonalizability, and uniform boundedness of $e^{tA}$) that
  $-\mathbb{K}$ is positive definite, every eigenvalue of $A$ has $\Re \lambda = 0$,
  $\alpha(A) = 0$, $A$ is diagonalizable, and $\|e^{tA}\| \le C$ uniformly for all
  $t \in \mathbb{R}$.
- **Repair**: `WaveSystems.lean` proves the exact equivalence
  `waveMatrix6_spectrallyUnstable_iff` together with `waveMatrix6_negDef_eigenvalues`: the system
  is spectrally unstable ($\alpha(A) > 0$) iff $\mathbb{K}$ has a strictly positive eigenvalue iff
  $-\mathbb{K}$ is not positive semidefinite, whereas when $-\mathbb{K}$ is positive definite all
  eigenvalues are purely imaginary with $\alpha(A) = 0$.

---

### Note 4 — Spectral radius versus spectral abscissa as $\phi \to +\infty$ (`MB_DLP_PMM.tex:1044`)

- **Source statement** (`MB_DLP_PMM.tex`, line 1044, Section 7.3): For the purely dissipative
  Al-Pd-Mn matrix $A$ with $\chi = 0.1\ \mathrm{GPa}$, $\alpha = 0$, and $\varsigma = e^\phi$, the
  text states: *"in particular, when $\chi < 0.4\ \mathrm{GPa}$, the spectral radius of $A$ goes
  to zero as $\phi$ increases."*
- **Mathematical discrepancy**: As $\phi \to +\infty$, the three real phason eigenvalues and the
  real parts of the six complex phonon eigenvalues all tend to $0$, so the **spectral abscissa**
  $\alpha(A) = \max_{\lambda \in \sigma(A)} \Re \lambda \to 0$. However, the complex elastic wave
  eigenvalues converge toward $\pm i\sqrt{215 \cdot 10^9 / 5100} \approx \pm 6493 i$ and
  $\pm i\sqrt{65 \cdot 10^9 / 5100} \approx \pm 3570 i$, so the **spectral radius**
  $\rho(A) = \max_{\lambda \in \sigma(A)} |\lambda|$ remains uniformly bounded below (by
  $\sqrt{215 \cdot 10^9 / (3 \cdot 5100)} \ge 3748$ for all $\phi \in \mathbb{R}$, and by $6492$
  for all $\phi \ge 15$) and does not converge to $0$.
- **Formal counterexample and repair**:
  `Papers.arxiv_2410_20570.alPdMn_spectralRadius_not_tendsto_zero_phi_atTop` in
  `Papers/arxiv_2410_20570/QuasicrystalBenchmarks.lean` proves both that
  $\alpha(A(\phi)) \to 0$ as $\phi \to +\infty$ (the intended statement) and that
  $\rho(A(\phi)) \not\to 0$ because $\rho(A(\phi)) \ge 6492$ for all $\phi \ge 15$.

---

### Note 5 — Real zero-eigenvalue crossing rather than Hopf bifurcation at $k_0 = 0.01$ (`MB_DLP_PMM.tex:1177`)

- **Source statement** (`MB_DLP_PMM.tex`, line 1177, Section 7.4): At $\varsigma = 0.178\
  \mathrm{GPa \cdot s / m^2}$, $\alpha = 0$, and $k_0 = 0.01\ \mathrm{GPa/m^2}$, the text
  states: *"As $\chi$ grows, the three real eigenvalues of $A$ move towards the half-plane with
  positive real part and for $\chi > \sim 1.8\ \mathrm{GPa}$ there is a Hopf-type transition
  towards instability."*
- **Mathematical discrepancy**: A Hopf bifurcation requires a complex-conjugate pair of non-real
  eigenvalues crossing the imaginary axis with nonzero imaginary part. Here, at the exact
  threshold $\chi_{\mathrm{crit}} = \sqrt{65 \times 0.054} = \sqrt{3.51} \approx 1.8735\
  \mathrm{GPa}$, instability occurs through a **static real zero-eigenvalue crossing** (two
  transverse real eigenvalues crossing $0$ into $(0, \infty)$), while all six non-real complex
  eigenvalues stay strictly in the open left half-plane $\{\Re z < 0\}$ both at threshold (for all
  $\varsigma > 0$) and beyond threshold (e.g., at $\chi = 1.9\ \mathrm{GPa}$, $\phi = 19$).
- **Formal counterexample and repair**:
  `Papers.arxiv_2410_20570.alPdMn_k0_001_transition_real_not_hopf` in
  `Papers/arxiv_2410_20570/QuasicrystalBenchmarks.lean` proves that at $\chi_{\mathrm{crit}} \in
  (1.873, 1.874)$ and every $\varsigma > 0$, $0 \in \sigma(A)$ while every non-real eigenvalue has
  $\Re z < 0$, and at $\chi = 1.9\ \mathrm{GPa}$, $\phi = 19$ there is a positive real eigenvalue
  in $(0.008, 0.009)$ while all non-real eigenvalues still satisfy $\Re z < 0$.

---

### Note 6 — Complex $\varepsilon$-pseudospectrum crosses the imaginary axis at $\varepsilon = 10^{-6}$ (`MB_DLP_PMM.tex:991`)

- **Source statement** (`MB_DLP_PMM.tex`, line 991, Section 7.3): For the dissipative Al-Pd-Mn
  matrix $A$ at $\chi = 0.1\ \mathrm{GPa}$ and $\phi = 19$, the text states: *"For
  $\varepsilon \le 10^{-6}$, $\sigma_\varepsilon(A)$ is completely contained in the left half part
  of the complex plane."*
- **Mathematical discrepancy**: At $\chi = 0.1\ \mathrm{GPa}$ and $\phi = 19$, the longitudinal
  complex eigenvalues have very small negative real part ($\Re \lambda \approx -1.4 \times 10^{-4}$)
  and large eigenvector conditioning ($\kappa_2(V) \approx 6.5 \times 10^3$), so the resolvent
  norm $\|(zI - A)^{-1}\|_2$ exceeds $10^6$ at points in the open right half-plane near
  $z = 10^{-3} + i\sqrt{215 \cdot 10^9 / 5100}$. Thus $\sigma_{10^{-6}}(A)$ already crosses into
  $\{\Re z > 0\}$ and $\alpha_{10^{-6}}(A) > 0$. The qualitative finite-precision conclusion
  nevertheless holds at slightly smaller $\varepsilon$: for all $\varepsilon \le 10^{-8}$
  (including IEEE-754 double precision $\approx 2.2 \times 10^{-16}$), $\sigma_\varepsilon(A)
  \subseteq \{\Re z < 0\}$.
- **Formal counterexample and repair**:
  `Papers.arxiv_2410_20570.alPdMn_chi01_phi19_complexPseudospectrum_eps_1e6_crosses` in
  `Papers/arxiv_2410_20570/QuasicrystalPseudospectra.lean` proves that
  $\sigma_{10^{-6}}(A)$ intersects $\{\Re z > 0\}$ and $\alpha_{10^{-6}}(A) > 0$, while
  `alPdMn_chi01_phi19_complexPseudospectrum_leftHalfPlane_of_le_1e8` proves the sharp containment
  $\sigma_\varepsilon(A) \subseteq \{\Re z < 0\}$ for all $\varepsilon \in (0, 10^{-8}]$.

---

### Note 7 — Literal block-norm structured pseudospectrum destabilizes even at $(\chi, k_0) = (0.1, 0)$ and $(0.4, 0.09)$ (`MB_DLP_PMM.tex:856–869, 879–880, 1043, 1166`)

- **Source statement** (`MB_DLP_PMM.tex`, lines 856–869, 879–880, 1043, 1166): Definition
  (Section 6.4) defines the structured $\varepsilon$-pseudospectrum $\sigma_\varepsilon^{\mathrm{Str}}(A)$
  as $\bigcup_{\|E\|_2 < \varepsilon} \sigma(A + E)$ over all block-structured matrices
  $E = \begin{bmatrix} 0 & 0 & 0 \\ \frac{1}{\rho} E_1 & 0 & \frac{1}{\rho} E_2 \\ \frac{1}{\varsigma} E_2 & 0 & \frac{1}{\varsigma} E_3 \end{bmatrix}$
  with symmetric $E_1, E_2, E_3 \in \mathrm{Sym}(\mathbb{R}^3)$ constrained only by the single
  global norm bound $\|E\|_2 < \varepsilon$ (with $\varepsilon$ equal to the $2$-norm of the $5\%$
  $\chi$-perturbation matrix $\tilde{A}$). Later, lines 1043 and 1166 state that for
  $(\chi, k_0) = (0.1, 0)$ and $(\chi, k_0) = (0.4, 0.09)$, *"instability is never reached"* /
  *"stability is assured"*.
- **Mathematical discrepancy**: Because the nominal $5\%$ $\chi$-perturbation matrix $\tilde{A}$
  has $2$-norm $\varepsilon_5 \approx 0.05 \chi / \rho \approx 9.8 \times 10^2$ (at $\chi = 0.1\
  \mathrm{GPa}$) to $3.9 \times 10^3$ (at $\chi = 0.4\ \mathrm{GPa}$), whereas the phason block
  $A_3$ is scaled by $1/\varsigma$ and has norm $< 45$ (for $\phi \ge 15$) and $< 6$ (for
  $\phi \ge 17$), the single global bound $\|E\|_2 < \varepsilon_5$ permits a pure-$E_3$
  perturbation ($E_1 = E_2 = 0$) whose norm is $\ll \varepsilon_5$ yet completely overwhelms $A_3$
  and pushes a real eigenvalue into $(0, \infty)$ even at $(\chi, k_0) = (0.1, 0)$ and
  $(0.4, 0.09)$. The numerical plots in the paper avoid this artifact by sampling random $E_i$
  with separate componentwise physical scales, rather than optimizing over the literal global
  2-norm ball $\|E\|_2 < \varepsilon_5$.
- **Formal counterexample and analysis**:
  `Papers.arxiv_2410_20570.alPdMn_literal_structuredPseudospectrum_instability_at_chi01` in
  `Papers/arxiv_2410_20570/QuasicrystalPseudospectra.lean` proves that under the literal
  Definition of lines 856–869 with the $5\%$-$\chi$ budget $\varepsilon_5$,
  $\sigma_{\varepsilon_5}^{\mathrm{Str}}(A)$ already contains strictly positive real eigenvalues at
  both $(\chi, k_0) = (0.1, 0)$ and $(\chi, k_0) = (0.4, 0.09)$ across all $\phi \in [15, 20]$
  while $A$ remains Hurwitz stable. The exact pure-$E_3$ destabilization threshold
  `pureE3CriticalThreshold` and its strict monotonicity in $k_0$ and $\chi$ are proved in
  `alPdMn_pureE3_stability_threshold_iff`.
