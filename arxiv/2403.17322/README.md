# A Novel Directly Energy-Preserving Method for Charged Particle Dynamics (`arXiv:2403.17322v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, remarks, and analytical benchmark
systems of Yexin Li, Ping Jiang, and Haochen Li, *"A novel directly energy-preserving method for
charged particle dynamics"* (`arXiv:2403.17322v1`, compiled source `DG-20240228.tex`).

## Formalization Notes

The notes below record three formula discrepancies encountered while formalizing the compiled TeX source
`DG-20240228.tex` of Yexin Li, Ping Jiang, and Haochen Li, *"A novel directly energy-preserving
method for charged particle dynamics"* (`arXiv:2403.17322v1`), together with the corresponding
Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2403_17322`.

*(Note: Remark 4.1 (`DG-20240228.tex` lines 478–481) is the authors' own
published erratum note correcting the vertical-axis scale of the empirical plot `Fig. 5(b)` relative
to the journal version; it does not affect any analytical equation or theorem.)*

---

### 1. Half-Step Ordering in the Split $(\mathbf{x}, \mathbf{v})$ Form of CIDG-C (Remark 3.2)

- **Compiled location**: `DG-20240228.tex`, Section 3, Remark 3.2 (lines
  324–350), referencing Eqs. (3.5)–(3.6) (lines 255–259).
- **Statement in source**: Equations (3.4)–(3.6) define CIDG-C as
  $\Psi_h = \Phi_{h/2} \circ \Phi^*_{h/2}$, where the first half-step Eq. (3.5) applies
  CIDG-II with swapped discrete gradient $\bar{\nabla} H(\mathbf{z}^n, \mathbf{z})$ and the second
  half-step Eq. (3.6) applies CIDG-I with forward discrete gradient
  $\bar{\nabla} H(\mathbf{z}^{n+1}, \mathbf{z})$. In Remark 3.2, substituting
  $H(\mathbf{x}, \mathbf{v}) = \frac{1}{2}\mathbf{v}^\top \mathbf{v} + U(\mathbf{x})$ writes
  $\bar{\nabla} U(\mathbf{x}, \mathbf{x}^n)$ in the first half-step (lines 330–336) and
  $\bar{\nabla} U(\mathbf{x}, \mathbf{x}^{n+1})$ in the second half-step (lines 342–347), which
  instead corresponds to the reversed composition $\Phi^*_{h/2} \circ \Phi_{h/2}$.
- **Counterexample (`Papers/arxiv_2403_17322/Errata.lean`)**: For the smooth field $\mathbf{B} = 0$
  and smooth non-separable potential $U(x, y, z) = x y$ (`bilinearPotential`), with step $h = 2$
  ($\tau = 1$) from $(\mathbf{x}^0, \mathbf{v}^0) = ((0, 0, 0), (1, 2, 0))$, both Eqs. (3.5)–(3.6)
  (`cidgCStep`) and the literal displayed system of Remark 3.2 (`IsRemark32LiteralStep`) admit
  unique global solutions on $\mathbb{R}^6$, yielding distinct states
  $(\mathbf{x}^1, \mathbf{v}^1) = ((-2, 5, 0), (-3, 4, 0))$ versus $((1, 2, 0), (-1, 0, 0))$
  (`cidgCStep_bilinearPotential_iff`, `isRemark32LiteralStep_bilinearPotential_iff`,
  `remark32_literal_not_equiv_cidgCStep`).
- **Repair (`Papers/arxiv_2403_17322/CIDGScheme.lean`)**: Using $\bar{\nabla} U(\mathbf{x}^n, \mathbf{x})$
  in the first half-step and $\bar{\nabla} U(\mathbf{x}^{n+1}, \mathbf{x})$ in the second half-step
  (`IsRemark32RepairedStep`) is equivalent to Eqs. (3.5)–(3.6) for every
  differentiable potential $U$ (`cidgCStep_phaseEquiv_iff_repaired`). Moreover, the literal
  displayed system of Remark 3.2 is equivalent to $\Phi^*_{h/2} \circ \Phi_{h/2}$
  (`isRemark32LiteralStep_iff_cidgIStep_cidgIIStep`), still conserves $H$ and is time-symmetric, and
  coincides with Eqs. (3.5)–(3.6) whenever $U(x, y, z) = U_0(x) + U_1(y) + U_2(z)$
  is coordinate-separable (`isRemark32LiteralStep_iff_cidgCStep_of_separable`), as in Subsection 4.2.

---

### 2. Extra Radial Factor in the Static Cylindrical Vector Potential (Eq. (4.1))

- **Compiled location**: `DG-20240228.tex`, Subsection 4.1, Eq. (4.1) and
  line 379.
- **Statement in source**: Line 377 specifies $\mathbf{B} = \nabla \times \mathbf{A} = R\mathbf{e}_z$
  with cylindrical radius $R = \sqrt{x^2 + y^2}$, and line 379 writes the cylindrical vector
  potential as $\mathbf{A} = \frac{R^2}{3} R \mathbf{e}_\xi$.
- **Counterexample (`Papers/arxiv_2403_17322/Errata.lean`)**: Relative to the unit azimuthal basis
  vector $\mathbf{e}_\xi = (-y/R, x/R, 0)$ on $\{R > 0\}$ (`offZAxis`), the literal expression
  $\mathbf{A} = \frac{R^2}{3} R \mathbf{e}_\xi = \frac{R^3}{3}\mathbf{e}_\xi$
  (`staticVecPotentialLiteral`) satisfies
  $\nabla \times \mathbf{A} = \frac{1}{R}\frac{d}{dR}(R \cdot \frac{R^3}{3})\mathbf{e}_z = \frac{4}{3}R^2\mathbf{e}_z$
  (`curl3D_staticVecPotentialLiteral`). At the subsection's initial position
  $\mathbf{x}_0 = (0, 1, 0)$ ($R = 1$), this gives $(0, 0, 4/3) \neq (0, 0, 1) = \mathbf{B}(\mathbf{x}_0)$
  (`curl3D_staticVecPotentialLiteral_ne_staticMagField`).
- **Repair (`Papers/arxiv_2403_17322/BenchmarkFields.lean`)**: Dropping the duplicate factor of $R$
  so that $\mathbf{A} = \frac{R^2}{3}\mathbf{e}_\xi$ (`staticVecPotential`, matching the canonical
  angular momentum $p = R^2 \dot{\xi} + \frac{1}{3}R^3$ in Eq. (4.3)) gives
  $\nabla \times \mathbf{A} = R\mathbf{e}_z = \mathbf{B}$ at every point off the $z$-axis
  (`curl3D_staticVecPotential`).

---

### 3. Sign of the Vertical Component in the Tokamak Vector Potential (Eq. (4.8))

- **Compiled location**: `DG-20240228.tex`, Subsection 4.3, Eq. (4.8)
  (lines 499–501), paired with Eqs. (4.7) and (4.9) (lines 495–508).
- **Statement in source**: For the axisymmetric tokamak magnetic field
  $\mathbf{B} = -\frac{2y + xz}{2R^2}\mathbf{e}_x + \frac{2x - yz}{2R^2}\mathbf{e}_y + \frac{R - 1}{2R}\mathbf{e}_z$
  (Eq. (4.9), equivalent to Eq. (4.7) for $B_0 = 1, R_0 = 1, q = 2$), Eq. (4.8) writes the vector
  potential as
  $\mathbf{A} = \frac{z}{2R}\mathbf{e}_R + \frac{(1 - R)^2 + z^2}{4R}\mathbf{e}_\xi + \frac{\ln R}{2}\mathbf{e}_z$.
- **Counterexample (`Papers/arxiv_2403_17322/Errata.lean`)**: With $+\frac{\ln R}{2}\mathbf{e}_z$
  (`tokamakVecPotentialLiteral`), the toroidal component of the curl cancels:
  $(\nabla \times \mathbf{A})_\xi = \frac{\partial}{\partial z}\left(\frac{z}{2R}\right) - \frac{\partial}{\partial R}\left(\frac{\ln R}{2}\right) = \frac{1}{2R} - \frac{1}{2R} = 0$
  instead of $\frac{1}{R}$, so $\nabla \times \mathbf{A} - \mathbf{B} = (y/R^2, -x/R^2, 0) \neq 0$
  everywhere off the $z$-axis (`curl3D_tokamakVecPotentialLiteral_ne_tokamakMagField`), including at
  the subsection's initial position $\mathbf{x}_0 = (1.05, 0, 0)$ where
  $(\nabla \times \mathbf{A})_y = 0 \neq \frac{20}{21} = B_y(\mathbf{x}_0)$
  (`curl3D_tokamakVecPotentialLiteral_initPos_ne`).
- **Repair (`Papers/arxiv_2403_17322/BenchmarkFields.lean`)**: Changing the vertical sign to
  $\mathbf{A} = \frac{z}{2R}\mathbf{e}_R + \frac{(1 - R)^2 + z^2}{4R}\mathbf{e}_\xi - \frac{\ln R}{2}\mathbf{e}_z$
  (`tokamakVecPotential`) yields $\nabla \times \mathbf{A} = \mathbf{B}$ everywhere off the $z$-axis
  (`curl3D_tokamakVecPotential`).

## Source & Attribution

- **Title**: *A novel directly energy-preserving method for charged particle dynamics*
- **Author(s)**: Yexin Li, Ping Jiang, Haochen Li
- **Copyright**: Copyright © 2024 Yexin Li, Ping Jiang, Haochen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17322 (`arXiv:2403.17322v1`); DOI: https://doi.org/10.1016/j.cam.2024.115869; *J. Comput. Appl. Math.*, 446 (2024) 115869.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2403_17322/` live inside `namespace Papers.arxiv_2403_17322` and
depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms, external megatheorems, or unproved conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2 (Eqs. (2.1)–(2.6))**: Equivalence of the
    second-order Newton–Lorentz equation, the first-order velocity–position ODE system with
    skew-symmetric magnetic matrix $\mathbf{S}(\mathbf{x})$, and the non-canonical Hamiltonian
    system $\dot{\mathbf{z}} = K(\mathbf{z})\nabla H(\mathbf{z})$ on $\mathbb{R}^6$, together with
    continuous conservation of $H(\mathbf{z}) = \frac{1}{2}\mathbf{v}^\top\mathbf{v} + U(\mathbf{x})$.
  - **Section 3 (Eqs. (3.1)–(3.6), Theorem 3.1, Remarks 3.1–3.2)**: The Itoh–Abe coordinate
    increment discrete gradient schemes CIDG-I ($\Phi_h$), CIDG-II ($\Phi^*_h$), and their symmetric
    composition CIDG-C ($\Psi_h = \Phi_{h/2} \circ \Phi^*_{h/2}$); exact single-step and multi-step
    Hamiltonian energy conservation; adjointness and time-symmetry; local Banach fixed-point
    solvability and uniqueness; order-1 ($O(h^2)$) local truncation bounds for CIDG-I/II and
    order-2 ($O(|h|^3)$ local truncation and $O(h^2)$ finite-horizon global convergence) accuracy for
    CIDG-C when $\mathbf{B} \in C^2$ and $U \in C^3$; the $\varepsilon \to 0$ diagonal perturbation
    limit of Remark 3.1; and the two-stage $(\mathbf{x}, \mathbf{v})$ velocity-midpoint formulation
    of Remark 3.2.
  - **Section 4 (Subsections 4.1–4.3)**: Analytical electromagnetic fields,
    potentials, cylindrical and axisymmetric toroidal coordinate transformations (Eqs. (4.7)
    and (4.9)), curl and divergence-free identities, exact continuous conservation of
    energy and canonical angular/toroidal momenta (Eq. (4.3) and Subsection 4.3), and
    instantiation of local IVP existence and CIDG-C energy conservation, symmetry, and order-2
    convergence at the initial conditions and step sizes of Subsections 4.1, 4.2, and 4.3.
- **Empirical material outside theorem scope**: Octave 8.2.0 wall-clock timing comparisons
  (`Table 1`) and floating-point trajectory/error plots (`Figures 1–6`, including the authors'
  `Fig. 5(b)` vertical-axis correction note in Remark 4.1).
- **Statement discrepancies**: Three formula discrepancies in Remark 3.2, Eq. (4.1), and
  Eq. (4.8) are documented with counterexamples and amended statements in `## Formalization Notes` and
  `Papers/arxiv_2403_17322/Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_17322/LorentzSystem.lean` | Section 2: magnetic matrix $\mathbf{S}(\mathbf{x})$, phase-space equivalence, skew-symmetric Poisson matrix $K(\mathbf{z})$, Lorentz Hamiltonian $H(\mathbf{z})$, equivalence of ODE formulations, continuous energy conservation, and $C^k$ / ball-Lipschitz estimates |
| `Papers/arxiv_2403_17322/CIDGScheme.lean` | Section 3: CIDG-I, CIDG-II, and CIDG-C step relations, exact single-step and trajectory energy conservation, adjointness, relational time-symmetry, Remark 3.1 diagonal perturbation limit, and Remark 3.2 split $(\mathbf{x}, \mathbf{v})$ formulations |
| `Papers/arxiv_2403_17322/CIDGConvergence.lean` | Section 3 (Theorem 3.1): set-indexed flow maps `cidgIFlow`, `cidgIIFlow`, `cidgCFlow`, local unique solvability, flow time-symmetry, order-1 local error for CIDG-I/II, order-2 local ($O(\lvert h\rvert^3)$) and global ($O(h^2)$) convergence for CIDG-C, and Picard–Lindelöf local IVP bridge |
| `Papers/arxiv_2403_17322/BenchmarkFields.lean` | Section 4: cylindrical/toroidal frames, static electromagnetic field (4.1), cubic–quartic potential test (4.2), tokamak toroidal-to-Cartesian field identity (4.3), curl/divergence identities, and continuous momentum invariants |
| `Papers/arxiv_2403_17322/Experiments.lean` | Section 4: CIDG-I/II/C multi-step energy conservation and local IVP + order-2 CIDG-C convergence instantiated at the initial states of Subsections 4.1, 4.2, and 4.3 |
| `Papers/arxiv_2403_17322/Errata.lean` | Counterexamples and amended statements for Remark 3.2, Eq. (4.1), and Eq. (4.8) |
| `Papers/arxiv_2403_17322.lean` | Top-level umbrella re-exporting all six modules |

Reusable, paper-independent theory developed in `PaperLib/NumericalAnalysis/TimeIntegration/`:
- `CoordinateDiscreteGradient.lean` — Itoh–Abe coordinate increment discrete gradient calculus, telescoping identities, interval-integral bounds, and energy-preserving step relations.
- `DiscreteGradientSolver.lean` — Local Banach contraction solvability, uniqueness, adjoint inversion, and time-symmetry on closed supremum-norm balls.
- `SymmetricStepOrder.lean` — Signed-step Taylor remainders on closed intervals, Hairer–Lubich–Wanner symmetric order-2 cancellation theorem, and closed-ball discrete Grönwall convergence.
- `DiscreteGradientOrder.lean` — Second-order discrete-gradient Taylor expansion and smooth local/global second-order convergence of symmetric CIDG integrators.
