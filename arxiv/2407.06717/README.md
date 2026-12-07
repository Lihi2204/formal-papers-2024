# Formalization of *Acoustic axes conditions revised* (`arXiv:2407.06717v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical and boundary-case discrepancies encountered in the compiled
source `main.tex` (up to `\end{document}` at line 1510) of
Yakov Itin, *Acoustic axes conditions revised* (`arXiv:2407.06717v1`), together with their
formalized repairs and Born-stable crystal counterexamples in
`Papers/arxiv_2407_06717/Counterexamples.lean`.

### 1. General Cubic Discriminant Term in Equation (2.7) (`main.tex:128`)

- **Compiled source**: Equation (2.7) writes the discriminant of the monic cubic
  $\lambda^3 + M\lambda^2 + P\lambda + Q = 0$ as
  $\Delta = M^2 P^2 - 4 P^3 - 4 M^2 Q^2 + 18 M P Q - 27 Q^2 = 0$.
- **Note**: The third term prints $-4 M^2 Q^2$ (degree $8$ in the eigenvalues) instead of
  the cubic discriminant term $-4 M^3 Q$ (degree $6$). Note that once $M = -\mathrm{tr}\,\mathbf{Y}
  = 0$ is substituted on lines 180–182 (Eq. (2.16)), both expressions agree on
  $-4 P^3 - 27 Q^2 = 0$, so Eq. (2.17) and Proposition 1 are unaffected.
- **Counterexample and formalization**: `counterexample_printed_cubic_discriminant` constructs the
  Born-stable isotropic medium $\lambda = 0, \mu = 1, \rho = 1$ along $\mathbf{n} = (1, 0, 0)$,
  whose positive-definite Christoffel tensor $\Gamma = \mathrm{diag}(2, 1, 1)$ is an acoustic axis
  with $M = -4, P = 5, Q = -2$: `cubicDiscriminant M P Q = 0`, whereas the printed expression
  evaluates to $256 \ne 0$. `Defs.cubicDiscriminant` and
  `DiscriminantAndAdjoint.cubicDiscriminant_eq_zero_iff_isAcousticAxis` use $-4 M^3 Q$.

### 2. Symmetrization Factor in the Diagonal Norris Tensor (Eq. (3.37), `main.tex:494`)

- **Compiled source**: In the eigenvector basis $\Gamma = \mathrm{diag}(\lambda_1, \lambda_2,
  \lambda_3)$, Equation (3.36) computes
  $[\mathbf{m}, \Gamma\mathbf{m}, \Gamma^2\mathbf{m}] = m_1 m_2 m_3 (\lambda_1 - \lambda_2)
  (\lambda_2 - \lambda_3)(\lambda_3 - \lambda_1)$, and Equation (3.37) (line 494)
  writes $\phi_{123} = (\lambda_1 - \lambda_2)(\lambda_2 - \lambda_3)(\lambda_3 - \lambda_1)$.
- **Note**: Because $\phi^{ijk}$ is defined as a fully symmetric third-order tensor via
  $[\mathbf{m}, \Gamma\mathbf{m}, \Gamma^2\mathbf{m}] = \phi^{ijk} m_i m_j m_k$ (line 477) and
  $\phi^{ijk} = \mathrm{sym}_{(i,j,k)}(\varepsilon^{irs} Y_r{}^j Y_s{}^p Y_p{}^k)$
  (line 535), all $3! = 6$ permutations of $(1, 2, 3)$ contribute to $m_1 m_2 m_3$, giving
  $\phi_{123} = \frac{1}{6}(\lambda_1 - \lambda_2)(\lambda_2 - \lambda_3)(\lambda_3 - \lambda_1)$.
- **Counterexample and formalization**: `counterexample_printed_norris_diagonal` evaluates the Born-stable
  orthorhombic crystal $(c_{11}, c_{22}, c_{33}, c_{12}, c_{13}, c_{23}, c_{44}, c_{55}, c_{66}) =
  (4, 5, 6, 0, 0, 0, 1, 2, 3)$ with $\rho = 1$ along $\mathbf{n} = (1, 0, 0)$, where
  $\Gamma = \mathrm{diag}(4, 3, 2)$ has `norrisTensor Γ 0 1 2 = -1/3` while the un-averaged product
  is $-2$. `MinimalPolyAndNorris.norrisTensor_diagonal_012` establishes the exact $\frac{1}{6}$
  identity.

### 3. Isotropic Longitudinal Wave Speed and Mass-Density Powers (`main.tex:1047, 1054–1058`)

- **Compiled source**: In Section 7.1, line 1047 writes the squared longitudinal wave speed as
  $v_L^2 = \gamma - 2\sigma = \frac{1}{3\rho}(2\mu + \lambda)$, and lines 1054–1058 write
  $\mathbf{Y}^2 = \frac{(\lambda+\mu)^2}{3}(n^i n^j + \frac{1}{3}g^{ij})$,
  $\mathbf{Y}^3 = \frac{(\lambda+\mu)^3}{3}(n^i n^j - \frac{1}{9}g^{ij})$,
  $\mathrm{tr}\,\mathbf{Y}^2 = \frac{2}{3}(\lambda+\mu)^2$, and
  $\mathrm{tr}\,\mathbf{Y}^3 = \frac{2}{9}(\lambda+\mu)^3$.
- **Note**: Substituting $\gamma = \frac{4\mu + \lambda}{3\rho}$ (line 1023) and
  $\sigma = -\frac{\lambda + \mu}{3\rho}$ (line 1038) gives
  $\gamma - 2\sigma = \frac{3(\lambda + 2\mu)}{3\rho} = \frac{\lambda + 2\mu}{\rho}$ without the
  factor of $3$ in the denominator; likewise, $\mathbf{Y} = \frac{\lambda+\mu}{\rho}(\mathbf{n}
  \otimes \mathbf{n} - \frac{1}{3}\mathbf{I})$ (line 1027) carries $\rho^{-2}$ in
  $\mathbf{Y}^2, \mathrm{tr}\,\mathbf{Y}^2$ and $\rho^{-3}$ in $\mathbf{Y}^3,
  \mathrm{tr}\,\mathbf{Y}^3$.
- **Counterexample and formalization**: `counterexample_printed_isotropic_speed_and_traces` verifies on
  the Born-stable isotropic medium $\lambda = 1, \mu = 1, \rho = 2$ along $\mathbf{n} = (1, 0, 0)$
  that $\gamma - 2\sigma = \frac{3}{2} \ne \frac{1}{2}$, $\mathrm{tr}\,\mathbf{Y}^2 = \frac{2}{3}
  \ne \frac{8}{3}$, and $\mathrm{tr}\,\mathbf{Y}^3 = \frac{2}{9} \ne \frac{16}{9}$.
  `IsotropicAndCubic.isotropic_wave_speeds`, `isotropic_reduced_sq`, `isotropic_reduced_cube`, and
  `isotropic_reduced_traces_and_discriminant` prove the exact formulas for all $\rho$.

### 4. Cubic Christoffel Entry Typo and Special-Anisotropy Face Diagonals (`main.tex:1068, 1109–1132`)

- **Compiled source**: Equation (7.11) (line 1068) prints $\gamma n_1 n_2$
  in the $(2, 1)$ entry of $\Gamma^{il}$ instead of $\delta n_1 n_2$. Lines 1109–1132 state that in
  an anisotropic cubic crystal ($\xi \ne 1$), acoustic axes occur only along the $3$ coordinate
  axes and $4$ body diagonals.
- **Note**: Symmetry requires $\Gamma^{21} = \Gamma^{12} = \frac{1}{\rho}\delta n_1 n_2$.
  For the classification of cubic acoustic axes, two degenerate parameter loci outside isotropy
  ($C_{11} - C_{12} \ne 2 C_{44}$) admit additional acoustic axes:
  1. When $\delta = C_{12} + C_{44} = 0$ ($\xi = 0 \ne 1$), which occurs inside the Born-stable
     region, all off-diagonal entries of $\Gamma(\mathbf{n})$ vanish identically, so every unit
     direction with two equal squared coordinates (such as the face diagonal
     $\frac{1}{\sqrt{2}}(1, 1, 0)$) is an acoustic axis.
  2. Without Born stability, when $C_{11} + C_{12} = 0$ ($\xi = -1$), face diagonals are again
     acoustic axes (Born stability $C_{11} - C_{12} > 0, C_{11} + 2 C_{12} > 0$ automatically
     forces $C_{11} + C_{12} > 0$).
- **Counterexample and formalization**: `counterexample_cubic_entry_gamma_vs_delta`,
  `counterexample_cubic_xi_zero_face_diagonal` (Born-stable anisotropic cubic crystal
  $C_{11} = 3, C_{12} = -1, C_{44} = 1, \rho = 1$ along $\frac{1}{\sqrt{2}}(1, 1, 0)$), and
  `counterexample_cubic_xi_neg_one_face_diagonal` establish sharpness; `IsotropicAndCubic` proves
  `christoffelTensor_cubic_apply`, `cubic_isAcousticAxis_iff`, and
  `cubic_isAcousticAxis_iff_of_bornStable`.

### 5. RTHC Parameter Formulas, Hexagonal Table Entry, and Coordinate-Plane Exceptions (`main.tex:1174, 1257, 1270, 1281–1296, 1322`)

- **Compiled source**:
  1. Line 1174 states that in the cubic case $a_{ii} = \alpha$, $a_{ij} = \beta - \gamma$, and
     $r_{ij} = 2\beta + \gamma$.
  2. Line 1257 gives $\sigma = \frac{1}{3}(a_{11} - a_{31})$ alongside $a_{11} = a_{31}$ for
     $\mathbf{n} = (1, 0, 0), \mathbf{q} = (0, 1, 0)$.
  3. The coordinate-axis table on line 1270 marks $\mathbf{n} = \mathbf{q} = (0, 1, 0)$ with
     `\checkmark` under `hexag.` while leaving $\mathbf{n} = \mathbf{q} = (1, 0, 0)$ unmarked (`-`).
  4. Lines 1281–1296 deduce $q_3 = 0, q_1 q_2 \ne 0$ and
     $(Y^{11} - Y^{33})(Y^{22} - Y^{33}) = r_{12}^2 n_1^2 n_2^2$ for off-axis $xy$-plane acoustic
     axes without assuming $r_{12} \ne 0$.
  5. Line 1322 states without qualification that the maximal number of acoustic axes on the
     $xy$-plane (including the coordinate axes) is $4$.
- **Discrepancies**:
  1. Using $|\mathbf{n}|^2 = 1$ in Eq. (7.11) gives $a_{ii} = (\alpha + \beta)/\rho = C_{11}/\rho$,
     $a_{ij} = \beta/\rho = C_{44}/\rho$ ($i \ne j$), and $r_{ij} = \delta/\rho =
     (C_{12} + C_{44})/\rho$.
  2. Substituting $a_{31} = a_{11}$ into $Y^{11} = \frac{1}{3}(2a_{11} - a_{21} - a_{31}) = \sigma$
     gives $\sigma = \frac{1}{3}(a_{11} - a_{21})$ rather than $\frac{1}{3}(a_{11} - a_{31}) = 0$.
  3. By transverse isotropy of hexagonal crystals ($a_{21} = a_{12} = C_{66}/\rho$ and
     $a_{31} = a_{32} = C_{44}/\rho$ with $C_{66} = (C_{11} - C_{12})/2$), neither $(1, 0, 0)$ nor
     $(0, 1, 0)$ is an acoustic axis unless $C_{66} = C_{44}$.
  4. When $r_{12} = 0$, an off-axis $xy$-plane direction can be an acoustic axis with out-of-plane
     polarization $\mathbf{q} = (0, 0, \pm 1)$ and $Y^{11} = Y^{22} \ne Y^{33}$, violating
     Eq. (7.43).
  5. When transverse-$q_z$ coordinate axes are present ($a_{11} = a_{21}$ and $a_{12} = a_{22}$,
     e.g. $C_{11} = C_{22} = C_{66}$), the $x$- and $y$-axes are acoustic axes without forcing the
     quadratic coefficients $a$ or $c$ in Eq. (7.45) to vanish, permitting $2$
     coordinate axes plus $4$ off-axis axes ($6$ total) in the $xy$-plane of a Born-stable crystal.
- **Counterexample and formalization**: Verified on Born-stable crystals in `Counterexamples.lean` via
  `counterexample_printed_cubic_rthc_params`, `counterexample_printed_rthc_transverse_sigma`,
  `counterexample_hexagonal_y_axis_not_acousticAxis`, `counterexample_rthc_xyPlane_r12_zero`, and
  `counterexample_rthc_xyPlane_six_axes` (exhibiting $6$ pairwise non-collinear unit acoustic axes
  in the $xy$-plane of the Born-stable tetragonal crystal $c_{11} = 4, c_{33} = 5,
  c_{12} = \frac{7}{2}, c_{13} = 0, c_{44} = 1, c_{66} = 4, \rho = 1$), with sharp repaired
  theorems in `RthcCrystals.lean` (`rthcCubic_params`, `rthc_coordAxis_x_transverse_y`,
  `hexagonal_xy_coordAxes_cond`, `rthc_xyPlane_isAcousticAxis_iff`,
  `rthc_xyPlane_total_card_le_four_of_no_transverse_coord`, `rthc_coordPlanes_card_le_twelve`, and
  `rthc_total_card_le_sixteen`).

## Source & Attribution

- **Title**: *Acoustic axes conditions revised*
- **Author(s)**: Yakov Itin
- **Copyright**: Copyright © 2024 Yakov Itin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06717 (`arXiv:2407.06717v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, propositions, equivalence diagrams, and
crystal-symmetry applications of Yakov Itin, *Acoustic axes conditions revised*
(`arXiv:2407.06717v1`), verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

All tensors, matrices, polynomials, and orthogonal rotations are modeled on shared `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`Elasticity.FourthOrderTensor (Fin 3)`,
`Elasticity.acousticTensor`, `Elasticity.deviatoric`, `Elasticity.isotropicElasticity`,
`Elasticity.voigtMatrixOfTensor`, `Elasticity.orthotropicBlockMatrix`, `Matrix (Fin 3) (Fin 3) ℝ`,
`Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `minpoly ℝ`, `Real.signedCbrt`, and
`Matrix.leviCivita3`). Minor typographical and boundary-case discrepancies in the compiled source
are documented in `## Formalization Notes` and paired with explicit Born-stable crystal counterexamples in
`Counterexamples.lean`.

## Module Map

- `Papers/arxiv_2407_06717.lean` — Top-level umbrella module exporting the formalization.
- `Papers/arxiv_2407_06717/Defs.lean` — Christoffel tensor $\Gamma$, trace scalar $\gamma$, reduced
  traceless Christoffel tensor $\mathbf{Y}$, acoustic-axis and pure longitudinal/shear predicates,
  speed parameter $\sigma$, prolate/oblate/spherical axis predicates, $3 \times 3$ characteristic
  polynomial and adjugate identities, and orthogonal diagonalization along acoustic axes.
- `Papers/arxiv_2407_06717/DiscriminantAndAdjoint.lean` — Section 2 and Sections 3.1–3.3: special
  propagation directions, depressed cubic discriminant condition (Proposition 1), speed-parameter
  bounds for positive definiteness, rank-one and adjoint matrix conditions (Propositions 2 and 3),
  Khatkevich's two-equation system, and Alshits–Lothe's seven-equation system.
- `Papers/arxiv_2407_06717/MinimalPolyAndNorris.lean` — Section 3.4 and Section 4: scalar triple
  product and fully symmetric traceless third-order Norris tensor $\phi^{ijk}$, minimal polynomial
  characterization of acoustic axes (Proposition 4), equivalence with the adjoint condition,
  component-wise generic and exceptional analyses, and equivalence between the Norris tensor and
  minimal polynomial conditions (Proposition 5).
- `Papers/arxiv_2407_06717/PolarizationAndEquiv.lean` — Sections 5 and 6: affine reduction to the
  symmetric trace-one orthogonal involution $\mathbf{Z}^2 = \mathbf{I}$, Rodrigues-formula solution
  $\mathbf{Z} = \mathbf{I} - 2\mathbf{q} \otimes \mathbf{q}$ (Proposition 6), polarization-vector
  representation $\mathbf{Y} = \sigma(\mathbf{I} - 3\mathbf{q} \otimes \mathbf{q})$ and uniqueness
  (Proposition 7), direct equivalence between discriminant and minimal polynomial conditions
  (Proposition 8), master `List.TFAE` equivalence theorem (`acousticAxis_tfae`), and second-order
  computational identities.
- `Papers/arxiv_2407_06717/InvariantDiagram.lean` — Secular eigenvalue/determinant equivalences,
  3D Levi-Civita permutation contractions and tensorial adjugate expansion, unconstrained vs. unit
  polarization equivalence, full nine-condition non-spherical `List.TFAE` matching Figure 2, and
  oblique polarization recovery formulas.
- `Papers/arxiv_2407_06717/IsotropicAndCubic.lean` — Sections 7.1 and 7.2: isotropic Hooke tensor,
  Voigt stability vs. wave-speed positivity, identical satisfaction of the discriminant condition;
  cubic Hooke tensor, complete acoustic-axis classification into $3$ coordinate axes and $4$ body
  diagonals, Born stability criterion, and Figure 3 dimensionless region comparison.
- `Papers/arxiv_2407_06717/RthcCrystals.lean` — Section 7.3: orthorhombic, tetragonal, and
  hexagonal Hooke tensors, unified RTHC Christoffel and reduced tensors, complete nine-row
  coordinate-axis polarization table, Boulanger–Hayes coordinate-plane quadratic, cyclic symmetry,
  sharp $4$-per-plane, $12$-plane, and $16$-total acoustic-axis counting bounds, oblique cross
  product formula, prolate/oblate sign criteria, and the hexagonal circular cone of acoustic axes.
- `Papers/arxiv_2407_06717/Counterexamples.lean` — Crystal symmetry-hierarchy bridges, compiling
  Born-stable crystal counterexamples for all items in `## Formalization Notes`, and intended-domain joint
  non-vacuity witnesses across prolate/oblate/spherical axes, orthorhombic oblique axes, and
  hexagonal acoustic cones.
