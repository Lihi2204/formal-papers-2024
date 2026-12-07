# Formalization of arXiv:2409.16545v2 — *Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the Two-Sphere*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Toshiaki Fujiwara, Ernesto Pérez-Chavela, and Shuqiang Zhu, *Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the Two-Sphere* ([arXiv:2409.16545v2](https://arxiv.org/abs/2409.16545), *Nonlinearity*, 2025, DOI: [10.1088/1361-6544/add232](https://doi.org/10.1088/1361-6544/add232))
- **Source**: `20250309Rigid-motion-revisionEPCTF.tex` (`arXiv:2409.16545v2`)
- **Modules**: `Papers/arxiv_2409_16545/{Setting,Symmetrical,Asymmetrical,SphericalRigidity,EuclideanRigidity,NewtonianR3}.lean` (namespace `Papers.arxiv_2409_16545`)
- **Shared `PaperLib` Infrastructure Used**:
  - `PaperLib.Analysis.SpecialFunctions.JacobiElliptic` (`Reciprocal.lean`, `Independence.lean`)
  - `PaperLib.Dynamics.RigidBody` (`InertiaTensor.lean`, `FrameMotion.lean`, `EulerAngles.lean`, `EulerEquations.lean`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

All differences from the source statements and source-precision clarifications discovered in
`20250309Rigid-motion-revisionEPCTF.tex` (`arXiv:2409.16545v2`, *Equivalence of Rigid
Motions and Relative Equilibria in the $N$-Body Problem on the Two-Sphere*, Toshiaki Fujiwara,
Ernesto Pérez-Chavela, and Shuqiang Zhu) are documented below:
(1) exact source location, (2) mathematical explanation, (3) compiling Lean 4
witness satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Variable-Radius $I_0 = 0$ Boundary Case in Proposition 2 (Section 3, lines 414–417)

1. **Source location**:
   - `20250309Rigid-motion-revisionEPCTF.tex`, Section 3, Proposition 2, lines 414–420.
2. **Mathematical clarification**:
   On $\mathbb{S}^2$ ($r_i = 1$) with $N \ge 1$ and positive masses $m_i > 0$, equal principal moments are necessarily strictly positive ($I_0 = I_1 = I_2 > 0$, proved unconditionally by `Papers.arxiv_2409_16545.isotropic_principalMoment_pos_of_unitSphere`), so Proposition 2 holds without extra hypotheses on $\mathbb{S}^2$.
   However, in the extended variable-radius setting of Eq. (1) and lines 171–172 (when $r_i = 0$ and all bodies sit at the origin $Q_i = 0$, or when $N = 0$), one has $I_x = I_y = I_z = 0$, so Euler's equations (15) reduce identically to $0 = 0$ and do not constrain $\Omega(t)$. Taking $N = 2$ unit masses with $r_i = 0$, $Q_i = (0, 0, 0)^T$, $U \equiv 0$, and the time-dependent rotation $R(t) = R_z(t^2) \in \mathrm{SO}(3)$ produces a valid rigid solution of Eq. (3) and Euler's matrix equation with $I = \mathrm{diag}(0, 0, 0)$ whose body angular velocity $\Omega(t) = (0, 0, 2t)^T$ is non-constant ($\Omega(1) \ne \Omega(0)$).
3. **Compiling Lean boundary witness** (`Papers/arxiv_2409_16545/SphericalRigidity.lean`):
   - `Papers.arxiv_2409_16545.counterexample_isotropic_nonconst_bodyAngularVel` (constructs $m = (1, 1)$, $r = (0, 0)$, $Q = (0, 0)$, $I = (0, 0, 0)$, $R(t) = R_z(t^2)$, $U \equiv 0$, proving `IsSphericalNBodySolution`, `IsRigidMotion`, `IsMatrixEulerSolution (Matrix.diagonal I) Ω`, `I 0 = I 1`, `I 1 = I 2`, and `Ω 1 ≠ Ω 0`).
4. **Sharp amended theorems**:
   - Under `I 0 ≠ 0` (guaranteed unconditionally on $\mathbb{S}^2$ with `[Nonempty ι]` and positive masses by `Papers.arxiv_2409_16545.isotropic_principalMoment_pos_of_unitSphere`): `Papers.arxiv_2409_16545.const_bodyAngularVel_of_isotropic_spherical` (`Papers/arxiv_2409_16545/Setting.lean`) proves `∀ t, Ω t = Ω 0` and `IsRelativeEquilibrium q`.
   - Unconditionally across all radii `r` and positive masses `∀ i, 0 < m i` (covering $I_0 = I_1 = I_2 = 0$, where $Q_i = 0$ forces $q \equiv 0$): `Papers.arxiv_2409_16545.isRelativeEquilibrium_of_isotropic_spherical` (`Papers/arxiv_2409_16545/Setting.lean`) proves `IsRelativeEquilibrium q`.

---

### 2. Variable-Radius $Q \equiv 0$ Boundary Case in the Eigenvalue Remark (Section 3, line 384)

1. **Source location**:
   - `20250309Rigid-motion-revisionEPCTF.tex`, Section 3, line 384 ("Therefore, the eigenvalues are non-negative and at most one of them could be zero.").
2. **Mathematical clarification**:
   On $\mathbb{S}^2$ ($r_i = 1$) with $N \ge 1$ and positive masses $m_i > 0$, at most one principal moment can vanish (`Papers.arxiv_2409_16545.not_two_principalMoments_eq_zero_of_unitSphere`). In the extended variable-radius setting of lines 171–172 (if $r_i = 0$ and all bodies lie at the origin $Q_i = 0$, or when $\iota = \emptyset$), all three principal moments vanish: $I_x = I_y = I_z = 0$.
3. **Compiling Lean boundary witness** (`Papers/arxiv_2409_16545/SphericalRigidity.lean`):
   - `Papers.arxiv_2409_16545.counterexample_all_principalMoments_zero` (with `m = ![1, 1]` and `Q ≡ 0`, proves `(∀ i, 0 < m i)`, `inertiaTensor m Q = Matrix.diagonal ![0, 0, 0]`, and `I 0 = 0 ∧ I 1 = 0 ∧ I 2 = 0`).
4. **Sharp amended theorems** (`Papers/arxiv_2409_16545/SphericalRigidity.lean`):
   - Whenever `∃ i, Q i ≠ 0` (and `∀ i, 0 < m i`): `Papers.arxiv_2409_16545.not_two_principalMoments_eq_zero_of_exists_ne_zero` and `Papers.arxiv_2409_16545.principalMoment_one_two_pos_of_exists_ne_zero`.
   - On $\mathbb{S}^2$ (`Q i ⬝ᵥ Q i = 1`) with `[Nonempty ι]`: `Papers.arxiv_2409_16545.not_two_principalMoments_eq_zero_of_unitSphere`.

---

### 3. Implicit $|c| \ne 0$ Assumption in Proof of Proposition 3 (Section 4.1, lines 476–514)

1. **Source location**:
   - `20250309Rigid-motion-revisionEPCTF.tex`, Section 4.1, Proposition 3 and its proof (lines 434–514, specifically lines 480–490).
2. **Counterexample explanation**:
   Proposition 3 itself is true for all rigid motions with a zero eigenvalue $I_z = 0$ (which forces collinearity $x_i = y_i = 0$ for positive masses), **but** its proof divides by $|c|$ via $I_z \Omega_z = |c|\cos\theta \implies \cos\theta = 0$ and $\dot{\varphi} = |c|/I_x$, which silently fails when total spatial angular momentum vanishes ($c = 0$, e.g., stationary antipodal configurations or pure rotation around the collinear particle axis). At $c = 0$, Euler angles do not force $\theta = \pi/2$.
3. **Compiling Lean witness** (`Papers/arxiv_2409_16545/Symmetrical.lean`):
   - `Papers.arxiv_2409_16545.exists_stationary_collinear_c_zero_witness` (exhibits an active collinear positive-mass spherical $N$-body rigid motion with $I = \mathrm{diag}(2, 2, 0)$ and $c = 0$ that is nevertheless a relative equilibrium).
4. **Sharp amended theorems**:
   - `Dynamics.isRelativeEquilibrium_of_collinear_c1_rigidMotion` (`PaperLib/Dynamics/RigidBody/FrameMotion.lean`) and `Papers.arxiv_2409_16545.isRelativeEquilibrium_of_principalMoment_eq_zero` / `isRelativeEquilibrium_of_axisymmetric_zero_moment` (`Papers/arxiv_2409_16545/Symmetrical.lean`) establish relative equilibrium unconditionally across all $c \in \mathbb{R}^3$ (including $c = 0$), while `Papers.arxiv_2409_16545.eulerZXZ_axisymmetric_zero_moment_kinematics` (`Symmetrical.lean`) formalizes the paper's Euler-angle kinematic derivation under its exact nonvanishing hypothesis `nc ≠ 0`.

---

### 4. Mutual-Distance vs. Inner-Product Rigidity Under Galilean Drift in $\mathbb{R}^3$ (Section 1, Definition 1; Section 7, Theorem 2)

1. **Source location**:
   - `20250309Rigid-motion-revisionEPCTF.tex`, Section 1, Definition 1 (lines 74–76: "$q_i \cdot q_j$ are independent of time for all pair $(i, j)$, that is, all mutual distances among the particles remain constant along the motion") and Section 7 (Theorem 2, lines 1033–1075).
2. **Counterexample explanation**:
   On $\mathbb{S}^2$ ($|q_i| = 1$), constancy of mutual distances $|q_i - q_j|$ is strictly equivalent to constancy of all inner products $q_i \cdot q_j$. In $\mathbb{R}^3$, however, mutual-distance constancy (`IsDistanceRigidMotion`) is strictly weaker than Gram constancy (`IsRigidMotion`) and origin-centered uniform rotation (`IsRelativeEquilibrium`, Definition 2: $q_i(t) = \exp(\xi t) q_i(0)$): any $\mathrm{SE}(3)$-invariant Euclidean $N$-body solution remains a solution under constant linear drift $q_i(t) \mapsto q_i(t) + t v_0$ ($v_0 \ne 0$). Explicitly, taking two equal-mass bodies $m_0 = m_1 = 2$ in the Newtonian potential $U = \sum_{i \ne j} \frac{m_i m_j}{|q_i - q_j|}$ on the circular orbit shifted by $(0, 0, t)$ gives
   $$q_0(t) = (\cos t,\, \sin t,\, t)^T, \qquad q_1(t) = (-\cos t,\, -\sin t,\, t)^T,$$
   which solves $m_i \ddot{q}_i = \frac{\partial U}{\partial q_i}$ globally with constant separation $|q_0(t) - q_1(t)| = 2$, yet $|q_0(t)|^2 = 1 + t^2$ varies in time, so $q$ is neither a Gram rigid motion nor an origin-centered relative equilibrium.
3. **Compiling Lean counterexample** (`Papers/arxiv_2409_16545/NewtonianR3.lean`):
   - `Papers.arxiv_2409_16545.exists_drifted_newtonianR3_distanceRigidMotion_not_relativeEquilibrium` (proves `IsEuclideanNBodySolution`, `IsDistanceRigidMotion q`, the Galilean form `q t i = q₀ + t • v₀ + exp(t • ω^) *ᵥ (q 0 i - q₀)`, `¬ IsRigidMotion q`, and `¬ IsRelativeEquilibrium q`).
4. **Sharp amended theorems** (`Papers/arxiv_2409_16545/EuclideanRigidity.lean`, `NewtonianR3.lean`):
   - For Gram rigid motions (`IsRigidMotion q`, matching Definition 1 and Section 7's reduction $q_i(t) = R(t) Q_i$): `Papers.arxiv_2409_16545.isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution` and `isRigidMotion_iff_isRelativeEquilibrium_newtonianR3` prove `IsRigidMotion q ↔ IsRelativeEquilibrium q` unconditionally.
   - For mutual-distance rigid motions (`IsDistanceRigidMotion q`): `Papers.arxiv_2409_16545.isRelativeEquilibrium_of_euclideanDistanceRigidMotion_of_centerOfMass_zero` proves `IsRelativeEquilibrium q` once the center of mass and total linear momentum are fixed at zero (matching lines 1035–1038), while `Papers.arxiv_2409_16545.exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion` proves the exact unconstrained Galilean relative-equilibrium decomposition for arbitrary initial center-of-mass position and velocity.

---

### 5. Source Precision Clarifications (Non-Counterexample)

1. **Cotangent potential domain** (`20250309Rigid-motion-revisionEPCTF.tex`, Remark 2, lines 175–179):
   The paper writes $U = \sum_{i \ne j} m_i m_j \frac{q_i \cdot q_j}{\sqrt{1 - (q_i \cdot q_j)^2}}$ without explicitly specifying the non-collision / non-antipodal domain $|q_i \cdot q_j| < 1$ ($i \ne j$). `Papers.arxiv_2409_16545.curvedCotangentDomain` (`Papers/arxiv_2409_16545/Setting.lean`) makes this open $\mathrm{SO}(3)$-invariant differentiability domain explicit.
2. **Sign factor on the asymmetric separatrix** (`20250309Rigid-motion-revisionEPCTF.tex`, Section 5.2, lines 904–959):
   In Eqs. (28) and (29) and the $2 \times 2$ separatrix linear system in the proof of Proposition 7, the paper takes positive square roots while omitting the sign $\sigma = \mathrm{sgn}(\Omega_0(0)\Omega_2(0)) \in \{-1, 1\}$. `PaperLib.Dynamics.RigidBody.EulerEquations` (`separatrix_mul_zero_one`, `separatrix_mul_two_zero`, `eulerSeparatrixMatrix`) and `Papers/arxiv_2409_16545/Asymmetrical.lean` retain $\sigma$ explicitly, confirming that $\det M(I, \sigma) = \frac{2 I_1 (I_0 - I_2)^2 (I_0 - I_1 + I_2)}{I_0 I_2} > 0$ depends only on $\sigma^2 = 1$ and the impossibility holds across both sign branches.
3. **Unordered principal-moment axis swaps in Proposition 4** (`20250309Rigid-motion-revisionEPCTF.tex`, Section 4.3, lines 632–703):
   `Papers.arxiv_2409_16545.const_bodyAngularVel_of_symmetric_ne_zero` (`Papers/arxiv_2409_16545/Symmetrical.lean`) handles all three equal-eigenvalue configurations (`I 0 = I 1`, `I 1 = I 2`, `I 0 = I 2`) directly via $\mathrm{SO}(3)$ coordinate-rotation swaps without assuming `Q ∈ D` or $\mathrm{SO}(3)$-invariance of `D`.

## Source & Attribution

- **Title**: *Equivalence of Rigid Motions and Relative Equilibria in the N-Body Problem on the Two-Sphere*
- **Author(s)**: Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu
- **Copyright**: Copyright © 2025 Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16545 (`arXiv:2409.16545v2`; *Nonlinearity*, 2025, DOI: https://doi.org/10.1088/1361-6544/add232)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Reusable Extended Jacobi Elliptic Toolkit (`PaperLib.Analysis.SpecialFunctions.JacobiElliptic`)**:
   - Extended `TauCeti.Real.jacobiSn`, `jacobiCn`, `jacobiDn` across $k^2 < 1$, the hyperbolic separatrix $k^2 = 1$, and the reciprocal-modulus regime $k^2 > 1$ (`jacobiSnExt`, `jacobiCnExt`, `jacobiDnExt`), proving universal Pythagorean identities, universal autonomous ODEs, global real-analyticity on $\mathbb{R}$, level-curve surjectivity, and functional linear independence on nontrivial intervals $[a, b]$ ($a < b$) for Jacobi products ($k^2 \ne 1$), hyperbolic separatrix modes, and trigonometric modes, plus a sharpness witness at $k = 1$.
2. **Reusable Rigid-Body Mechanics (`PaperLib.Dynamics.RigidBody`)**:
   - **Inertia tensor & $\mathrm{SO}(3)$ principal axes (`InertiaTensor.lean`)**: algebraic API, positive semidefiniteness, $\mathrm{O}(3)/\mathrm{SO}(3)$ equivariance, sorted $\mathrm{SO}(3)$ spectral diagonalization, axis-swap conjugation, collinearity from vanishing moments, triangle identities, and energetic bounds $I_0(2K) \le |C|^2 \le I_2(2K)$.
   - **Moving-frame kinematics & rigid motions (`FrameMotion.lean`)**: hat-map conjugation, $\mathrm{SO}(n)$ skew exponentials, body/spatial angular velocities, first- and second-order moving-frame transport identities, explicit Gram–Schmidt $\mathrm{SO}(3)$ $C^2$ frame lift for non-collinear rigid motions, and unconditional $C^1$ collinear rigidity (including $c = 0$).
   - **Proper $Z$–$X$–$Z$ Euler angles (`EulerAngles.lean`)**: elementary rotations, global $\mathrm{SO}(3)$ surjectivity (`exists_eulerZXZ_eq` with $\theta \in [0, \pi]$), Euler kinematic equations (`bodyAngularVel_eulerZXZ`), and spatial angular-momentum projection.
   - **Euler equations (`EulerEquations.lean`)**: matrix/principal-axis equivalence, conserved kinetic energy $2K$ and angular momentum $|C|^2$, real-analytic Cauchy uniqueness, unified closed-form integration across axisymmetric, stationary, Jacobi elliptic, and hyperbolic separatrix regimes, mode linear independence, and invertible separatrix coefficient matrix `eulerSeparatrixMatrix`.
3. **Spherical $N$-Body Rigidity (`Setting.lean`, `Symmetrical.lean`, `Asymmetrical.lean`, `SphericalRigidity.lean`)**:
   - Derived differential $\mathrm{SO}(3)$ invariance (`sum_cross_partialGrad_eq_zero`), angular-momentum and kinetic-energy conservation, principal-axis frame lifting, and Euler-substituted single-particle coefficient vectors.
   - Disproved impossible regimes in the symmetrical (Propositions 3 and 4) and asymmetrical (Propositions 6 and 7) cases, closing the proof of Theorem 1 (`isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution`, specialized to $\mathbb{S}^2$ and the curved cotangent potential `curvedCotangentPotential` with active rotating and negative witnesses).
4. **Euclidean $\mathbb{R}^3$ Extension & Newtonian Specialization (`EuclideanRigidity.lean`, `NewtonianR3.lean`)**:
   - Formalized unconstrained Euclidean $N$-body solutions (`IsEuclideanNBodySolution`), the zero-multiplier Pizzetti bridge (Eqs. (35) and (36)), Pizzetti's homographic body-frame equation (Eq. (32)), $\mathrm{SE}(3)$ invariance, linear momentum and center-of-mass reduction, mutual-distance rigidity (`IsDistanceRigidMotion`), Theorem 2 (both origin-centered and full Galilean forms), and the Newtonian $N$-body specialization with rotating and Galilean-drifted witnesses.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2409.16545v2`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Definitions 1–2, Remark 1) | `FrameMotion.lean`, `EuclideanRigidity.lean` | `IsRigidMotion`, `IsDistanceRigidMotion`, `IsRelativeEquilibrium`, `relativeEquilibrium_zAxis_cylindrical` |
| Sec. 1 & 6 (Theorem 1, Proof of Theorem 1) | `SphericalRigidity.lean` | `const_bodyAngularVel_of_diagonal_frame`, `isRelativeEquilibrium_of_sphericalRigidMotion`, `isRigidMotion_iff_isRelativeEquilibrium_on_sphere`, `isRigidMotion_iff_isRelativeEquilibrium_cotangent` |
| Sec. 2 (Basic settings, Sec. 2.1 Rotating frame) | `Setting.lean`, `FrameMotion.lean` | `IsSO3InvariantOn`, `sum_cross_partialGrad_eq_zero`, `IsSphericalNBodySolution`, `curvedCotangentPotential`, `rotatingFrame_body_accel_eq` |
| Sec. 3 (Euler's equations, Propositions 1–2) | `InertiaTensor.lean`, `Setting.lean`, `SphericalRigidity.lean` | `inertiaTensor`, `exists_principalFrame_of_noncollinear_sphericalRigidMotion`, `const_bodyAngularVel_of_isotropic_spherical`, `isRelativeEquilibrium_of_isotropic_spherical` |
| Sec. 4 (Symmetrical case, Propositions 3–4) | `Setting.lean`, `Symmetrical.lean` | `isRelativeEquilibrium_of_principalMoment_eq_zero`, `eulerZXZ_axisymmetric_zero_moment_kinematics`, `const_bodyAngularVel_of_symmetric_pos`, `const_bodyAngularVel_of_symmetric_ne_zero` |
| Sec. 5 (Asymmetric case, Propositions 5–7, Lemmas 1–2) | `Asymmetrical.lean`, `EulerEquations.lean`, `JacobiElliptic.*` | `const_bodyAngularVel_of_asymmetric_boundary`, `strictAntiOn_ellipticModulusSq`, `not_nonseparatrix_of_asymmetric_spherical`, `not_separatrix_of_asymmetric_spherical`, `const_bodyAngularVel_of_asymmetric_spherical` |
| Sec. 7 (Euclidean $N$-body problem, Theorem 2, Eq. (32)) | `EuclideanRigidity.lean`, `NewtonianR3.lean` | `IsEuclideanNBodySolution`, `pizzetti_homographic_body_accel`, `isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution`, `exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion`, `isRigidMotion_iff_isRelativeEquilibrium_newtonianR3` |
| App. A–B (Euler angles, Explicit solution to Euler's equations) | `EulerAngles.lean`, `EulerEquations.lean` | `eulerZXZ`, `exists_eulerZXZ_eq`, `bodyAngularVel_eulerZXZ`, `eulerJacobiCurve`, `exists_eulerJacobiCurve_eq_of_isPrincipalEulerSolution` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/Reciprocal.lean` | 550 |
| `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/Independence.lean` | 341 |
| `PaperLib/Dynamics/RigidBody/InertiaTensor.lean` | 961 |
| `PaperLib/Dynamics/RigidBody/FrameMotion.lean` | 1,239 |
| `PaperLib/Dynamics/RigidBody/EulerAngles.lean` | 838 |
| `PaperLib/Dynamics/RigidBody/EulerEquations.lean` | 1,463 |
| `Papers/arxiv_2409_16545/Setting.lean` | 1,498 |
| `Papers/arxiv_2409_16545/Symmetrical.lean` | 742 |
| `Papers/arxiv_2409_16545/Asymmetrical.lean` | 659 |
| `Papers/arxiv_2409_16545/SphericalRigidity.lean` | 465 |
| `Papers/arxiv_2409_16545/EuclideanRigidity.lean` | 1,020 |
| `Papers/arxiv_2409_16545/NewtonianR3.lean` | 622 |
| **Total** | **10,398** |
