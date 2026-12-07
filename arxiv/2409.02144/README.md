# Note on Dirac monopole theory and Berry geometric phase (`arXiv:2409.02144v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Li-Chen Zhao, *Note on Dirac monopole theory and Berry geometric phase* (`arXiv:2409.02144v2`), based on the compiled source `Dirac_and_Berry_MS.tex` and its figures (`fig1.jpg`–`fig4.jpg`).

## Formalization Notes

The notes below record statement discrepancies identified during formalization of Li-Chen Zhao, *Note on Dirac monopole theory and Berry geometric phase*, `arXiv:2409.02144v2` (`Dirac_and_Berry_MS.tex`), together with Lean counterexamples and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unprojected First-Order Adiabatic Relation (`Dirac_and_Berry_MS.tex:102`)

- **Compiled source claim (`arXiv:2409.02144v2`, Section 3, `Dirac_and_Berry_MS.tex:102`)**: Equating first-order terms in $\frac{d\mathbf{R}}{dt}$ gives
  $$|V_{\pm}(\mathbf{R})\rangle \frac{d\gamma_{\pm}(\mathbf{R})}{d\mathbf{R}} = i \frac{d|V_{\pm}(\mathbf{R})\rangle}{d\mathbf{R}}.$$
- **Note**: In general, $\nabla_{\mathbf{R}} |V_{\pm}(\mathbf{R})\rangle$ has a nonzero component orthogonal to $|V_{\pm}(\mathbf{R})\rangle$ in $\mathbb{C}^2$, so $i D_{\mathbf{v}} |V_{\pm}(\mathbf{R})\rangle$ is not a scalar multiple of $|V_{\pm}(\mathbf{R})\rangle$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_02144.unprojected_firstOrder_false_at_unitZ` (`BerryConnection.lean`) proves that at $\mathbf{R} = (0, 0, 1)$ along $\mathbf{v} = (1, 0, 0)$, no $c \in \mathbb{C}$ satisfies $c\, |V_+(\mathbf{R})\rangle = i D_{\mathbf{v}} |V_+(\mathbf{R})\rangle$, and `unprojected_firstOrder_linearMap_false_at_unitZ` rules out any $\mathbb{R}$-linear map $L : \mathbb{R}^3 \to \mathbb{C}$.
  - `Papers.arxiv_2409_02144.unprojected_firstOrder_neg_false_at_negUnitZ` and `unprojected_firstOrder_linearMap_false_at_negUnitZ` (`BerryConnection.lean`) prove the analogous failures for $|V_-(\mathbf{R})\rangle$ at $\mathbf{R} = (0, 0, -1)$.
- **Formalization**: Taking the inner-product projection onto $|V_{\pm}(\mathbf{R})\rangle$ (as implicitly carried out in Eq. (7), `Dirac_and_Berry_MS.tex:103-105`) yields the exact equivalence `adiabatic_projected_schrodinger_iff` and `adiabatic_firstOrder_projection` (`BerryConnection.lean`), recovering `complexBerryConn`.

---

### 2. Sign in the $E_-$ Denominator: $R + Z$ vs. $R - Z$ (`Dirac_and_Berry_MS.tex:131`, `148`)

- **Compiled source claims (`arXiv:2409.02144v2`, Section 4, `Dirac_and_Berry_MS.tex:131`, `148`)**: Lines 131 and 148 write both branches as
  $$\gamma_{\pm}(\mathbf{R}) = \int_{\mathbf{R}_c}^{\mathbf{R}} \frac{Y\,dX - X\,dY}{2R(R + Z)}, \qquad \Delta\gamma_{\pm}(\mathbf{R}) = \int_{\mathbf{R}_c}^{\mathbf{R}} \frac{Y\,dX - X\,dY}{2R(R + Z)}.$$
- **Note**: Because $|V_-(\mathbf{R})\rangle = (Z - R,\, X + iY)^T$ satisfies $\langle V_-(\mathbf{R}) \mid V_-(\mathbf{R}) \rangle = 2R(R - Z)$ (`eigenStateNeg_norm_sq`), the real physical Berry connection for the $E_-$ branch is
  $$\mathbf{A}_-(\mathbf{R}) = \frac{Y \mathbf{e}_X - X \mathbf{e}_Y}{2R(R - Z)}$$
  (`berryConnNeg`), which has its Dirac string on $Z \ge 0$ (`diracStringNeg`) and Berry curvature $\nabla \times \mathbf{A}_- = +\frac{1}{2}\mathbf{R}/R^3$ (`vecCurl_berryConnNeg`, matching the $+1/2$ monopole charge stated at lines 118 and 144 and illustrated in Fig. 3). Using $R + Z$ in the denominator produces the $E_+$ connection (`berryConnPos`, curl $-\frac{1}{2}\mathbf{R}/R^3$) rather than the $E_-$ connection.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_02144.berryConnPos_ne_berryConnNeg` (`GeometricPhaseCircuits.lean`) proves `berryConnPos ≠ berryConnNeg` at $\mathbf{R} = (0, 1, 1)$.
  - `Papers.arxiv_2409_02144.circuitPhasePos_ne_circuitPhaseNeg_half` (`GeometricPhaseCircuits.lean`) proves `circuitPhasePos (1/2) ≠ circuitPhaseNeg (1/2)` (evaluating to $-\pi/2 \ne -3\pi/2$).
- **Formalization**: Both branches are formalized faithfully with their exact denominators (`berryConnPos` with $2R(R+Z)$ and `berryConnNeg` with $2R(R-Z)$), yielding consistent curvatures (`vecCurl_berryConnPos`, `vecCurl_berryConnNeg`), circuit phases (`circuitPhasePos_eq`, `circuitPhaseNeg_eq`), and Stokes identities (`circuitPhasePos_eq_sphericalCapUpper_stokes`, `circuitPhasePos_eq_stokes_lower`, `circuitPhaseNeg_eq_sphericalCapLower_stokes`, `circuitPhaseNeg_eq_stokes_upper`).

---

### 3. Single-Valued Potential Notation $\gamma_\pm(\mathbf{R})$ (`Dirac_and_Berry_MS.tex:88`, `108`)

- **Compiled source statements (`arXiv:2409.02144v2`, Sections 2–3, `Dirac_and_Berry_MS.tex:88`, `108`)**: Line 88 writes that $\gamma_{\pm}$ depends solely on $\mathbf{R}$ ("i.e., $\gamma_{\pm}$ should be expressed as $\gamma_{\pm}(\mathbf{R})$"), and Eq. (8) at line 108 writes $\tilde{\mathbf{A}}(\mathbf{R}) = \nabla_{\mathbf{R}}\gamma_{\pm}(\mathbf{R})$ (while line 106 explicitly cautions that $\gamma_{\pm}(\mathbf{R})$ cannot be an integrable function of $\mathbf{R}$).
- **Note**: Neither $\mathbf{A}_+$ on $\mathbb{R}^3 \setminus \mathrm{diracStringPos}$ nor $\mathbf{A}_-$ on $\mathbb{R}^3 \setminus \mathrm{diracStringNeg}$ can be the gradient of a single-valued $C^2$ real function $\gamma_\pm$, because $\nabla \times \mathbf{A}_\pm = \mp \frac{1}{2}\mathbf{R}/R^3 \ne 0$, and hence no single-valued $C^2$ complex function $\gamma_\pm : \mathbb{R}^3 \to \mathbb{C}$ can satisfy $\nabla_{\mathbf{R}} \gamma_\pm = \tilde{\mathbf{A}}_\pm$ either.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_02144.not_exists_c2_potential_berryConnPos`, `Papers.arxiv_2409_02144.not_exists_c2_potential_berryConnNeg`, `Papers.arxiv_2409_02144.not_exists_c2_complex_potential_eigenStatePos`, and `Papers.arxiv_2409_02144.not_exists_c2_complex_potential_eigenStateNeg` (`BerryCurvatureAndGauge.lean`) prove the non-existence of any real or complex $C^2$ scalar potential $\gamma_\pm$ whose gradient equals `berryConnPos` / `berryConnNeg` or `complexBerryConn eigenStatePos` / `complexBerryConn eigenStateNeg` off the respective Dirac strings.
  - `Papers.arxiv_2409_02144.nonintegrable_phase_two_paths` and `Papers.arxiv_2409_02144.liftedPath_strict_gt_direct` (`GeometricPhaseCircuits.lean`) exhibit distinct path integrals between $(0, -1, 0)$ and $(1, 0, 0)$ ($-\pi/4 \ne 3\pi/4$).
- **Formalization**: The phase variation $\gamma_{\pm}$ is formalized via path-dependent line integrals `TauCeti.pathIntegral` of `berryConnOneForm` and `adiabaticPathPhase`, while the vector fields $\tilde{\mathbf{A}}_\pm$ and $\mathbf{A}_\pm$ are analyzed directly without assuming a global potential.

---

### 4. Limit and Integral Ordering in Eq. (10) (`Dirac_and_Berry_MS.tex:150-151`)

- **Compiled source display (`arXiv:2409.02144v2`, Section 4, `Dirac_and_Berry_MS.tex:150-151`)**:
  $$\Delta\gamma_+ = \int_{-1}^{1} \lim_{Y\rightarrow 0^{\pm}} \frac{Y}{2(X^2+Y^2)}\,dX = \int_{-1}^{1} \frac{\pm \pi \delta(X)}{2}\,dX = \pm \pi/2.$$
- **Discrepancy / formalization note**: Exchanging the limit inside the Lebesgue integral gives the pointwise limit $\lim_{Y\to 0} \frac{Y}{2(X^2+Y^2)} = 0$ for every $X \ne 0$ (`tendsto_degenRegularizedIntegrand_zero`), so integrating the one-sided limit $Y \to 0^\pm$ inside $\int_{-1}^1 \cdots\,dX$ yields $0 \ne \pm \pi/2$ (`intervalIntegral_limUnder_degenRegularized_eq_zero`, `intervalIntegral_limUnder_degenRegularized_ne`), and the unregularized integral at $Y = 0$ also evaluates to $0 \ne \pm \pi/2$ (`degenRegularizedIntegral_zero`, `degenRegularizedIntegral_zero_ne_pi_div_two`). The Poisson-kernel value $\pm \pi/2$ arises by evaluating the integral at $Y \ne 0$ first (`degenRegularizedIntegral_eq`: $\arctan(1/Y)$) and taking the one-sided limit $Y \to 0^\pm$ *outside* the integral.
- **Lean results (`GeometricPhaseCircuits.lean`)**: `degenRegularizedIntegral_zero`, `degenRegularizedIntegral_zero_ne_pi_div_two`, `tendsto_degenRegularizedIntegrand_zero`, `intervalIntegral_limUnder_degenRegularized_eq_zero`, `intervalIntegral_limUnder_degenRegularized_ne`, `degenRegularizedIntegral_eq`, `tendsto_degenRegularizedIntegral_pos` ($\to \pi/2$), and `tendsto_degenRegularizedIntegral_neg` ($\to -\pi/2$).

## Source & Attribution

- **Title**: *Note on Dirac monopole theory and Berry geometric phase*
- **Author(s)**: Li-Chen Zhao
- **Copyright**: Copyright © 2025 Li-Chen Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02144 (`arXiv:2409.02144v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, mathematical derivations, circuit integrals, Stokes decompositions, gauge transformations, and multi-monopole constructions from `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

Several minor derivation and sign discrepancies in the compiled preprint—specifically the unprojected first-order adiabatic relation (line 102), the reuse of the $R + Z$ denominator for the $E_-$ branch (lines 131 and 148), the single-valued gradient notation $\gamma_\pm(\mathbf{R})$ (lines 88 and 108), and the limit-under-integral ordering in Eq. (10) (lines 150–151)—are proved false in literal form via explicit Lean counterexamples and repaired cleanly in the formalization; see `## Formalization Notes`. Brief informal background remarks on arbitrary $N$-fold linear degeneracies ($\mu_{\max} = (N-1)/2$, citing Berry 1984) and future non-Hermitian extensions appear here through the explicit two-mode model ($\mu = \mp 1/2$) and multi-monopole maps.

## Module Structure

- [`Papers/arxiv-2409.02144.lean`](Papers/arxiv_2409_02144/): root export module importing all six submodules below.
- [`Defs.lean`](Papers/arxiv_2409_02144/Defs.lean): shared definitions for the parameter space $\mathbb{R}^3$ (`ParamVec`), spinor space $\mathbb{C}^2$ (`Spinor`), Pauli Hamiltonian (`diracHam`), unnormalized eigenstates (`eigenStatePos`, `eigenStateNeg`, `altEigenStatePos`, `altEigenStateNeg`), Dirac strings (`diracStringPos`, `diracStringNeg`), phase vector potential and $1$-form (`phaseVectorPotential`, `phaseOneForm`), complex and physical Berry connections (`complexBerryConn`, `berryConnPos`, `berryConnNeg`, `berryConnNegAlt`, `berryConnOneForm`), monopole magnetic field (`monopoleField`), spherical circuits (`unitSphereCircuit`, `circuitPhasePos`, `circuitPhaseNeg`), and modified multi-monopole parameter maps (`doubleMonopoleMap`, `tripleMonopoleMap`).
- [`DiracStringEigenstates.lean`](Papers/arxiv_2409_02144/DiracStringEigenstates.lean): spectrum and degeneracy of $H(\mathbf{R})$ (Eq. (1)), eigenstate norms, orthogonality, nodal lines, endpoint characterization, and normalization behavior (Eq. (2)), phase-factor invariance (Eq. (4)), gauge equivalence to `altEigenStatePos` and `altEigenStateNeg`, and double/triple monopole degeneracy and nodal loci (Fig. 4).
- [`PhaseSingularityAndStokes.lean`](Papers/arxiv_2409_02144/PhaseSingularityAndStokes.lean): local exactness and closedness of `phaseOneForm` away from $0$, logarithmic winding-number identity and $2m\pi$ quantization on closed loops (Eq. (3)), homotopy invariance of `pullbackPhaseOneForm`, total spherical flux $4\pi\mu$, Dirac quantization $\mu = m/2$, punctured-sphere Stokes decomposition (Eq. (5), Figs. 2–3), and two-path difference reduction.
- [`BerryConnection.lean`](Papers/arxiv_2409_02144/BerryConnection.lean): adiabatic Schrödinger residual and inner-product projection (Eqs. (6)–(8)), counterexamples to the unprojected first-order equation at $(0, 0, \pm 1)$, explicit components of $\tilde{\mathbf{A}}_\pm$ (Eq. (9)), curl-free gradient imaginary part $\nabla \log \|V\|$ (vanishing for normalized/constant-norm states), and real physical Berry connections $\mathbf{A}_\pm$.
- [`BerryCurvatureAndGauge.lean`](Papers/arxiv_2409_02144/BerryCurvatureAndGauge.lean): curls `VectorCalculus3D.curl3D` and `Electromagnetism.curl3DC` showing $\nabla \times \mathbf{A}_\pm = \mp \frac{1}{2}\mathbf{R}/R^3$ off the respective Dirac strings, non-existence of global real or complex $C^2$ scalar potentials $\gamma_\pm$, and gauge invariance under shifting Dirac strings by $\nabla \arctan(Y/X)$ via `altEigenStatePos` and `altEigenStateNeg`.
- [`GeometricPhaseCircuits.lean`](Papers/arxiv_2409_02144/GeometricPhaseCircuits.lean): explicit three-segment path protocol (`pathProtocolPhasePos`), diamond and lifted-path non-integrability, the five $S^2$ latitude circuits of Fig. 1 ($Z_j = 0, \pm 0.5, \pm 0.98$), symmetric upper/lower punctured-sphere Kelvin–Stokes derivations and string-flux limits as $z \to \mp 1$ (Fig. 3, `circuitPhasePos_eq_sphericalCapUpper_stokes`, `circuitPhaseNeg_eq_sphericalCapLower_stokes`, `dirac_quantization_via_spherical_stokes_berryConnPos`, `dirac_quantization_via_spherical_stokes_berryConnNeg`), regularized degeneracy integral (Eq. (10)), multi-monopole pullbacks, horizontal loop limits (`doubleMonopole_horizontalCircle_phase`), curls (`VectorCalculus3D.curl3D`, `tripleMonopoleConnPos`), Jacobians (`VectorCalculus3D.jacobianMat3D`, Fig. 4), and the adiabatic path-state witness (`unitSphereCircuit_adiabaticPathState`).
