# Studying Wildfire Fronts Using Advection-Diffusion-Reaction Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical models, non-dimensionalization, travelling wave ODE
reduction, conservation laws, equilibrium and necessary-condition analysis, directional symmetry,
Algorithm 1 shooting objective properties, and unconditional non-degenerate existence witnesses
from *Studying wildfire fronts using advection-diffusion-reaction models* by Koondanibha Mitra,
Qiyao Peng, and Cordula Reisch (`arXiv:2401.17468`).

## Source & Attribution

- **Title**: *Studying wildfire fronts using advection-diffusion-reaction models*
- **Author(s)**: Koondanibha Mitra, Qiyao Peng, Cordula Reisch
- **Copyright**: Copyright © 2024 Koondanibha Mitra, Qiyao Peng, Cordula Reisch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17468 (`arXiv:2401.17468v1`); DOI: https://doi.org/10.1007/978-3-031-86169-7_19; arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 2–4 are proved with zero `sorry`s under standard Lean axioms:

- **Section 2 (Advection-diffusion-reaction models & non-dimensionalization)**: Formalization of
  the radiative thermal diffusivity $K(T) = k + \varepsilon \sigma T^3$, the extinguishing-fire
  (EF) reaction rate $\Psi_0$ (Equation (2)), the multi-dimensional and 1D dimensional ADR PDE
  system on arbitrary finite-dimensional real inner product spaces $E$ (Equation (1)), the
  persistent-fire (PF) history-dependent reaction rate $\Psi_2$ (Equation (3)), comparison theorems
  ($\Psi_0 \le \Psi_2$, coincidence before cooling, strict separation in the cooling tail), the
  linearized Arrhenius factor (Equation (4)), the non-dimensionalization variables and parameters
  (Equations (5)–(6)), the multi-dimensional and 1D dimensionless ADR-PF PDE system (Equation (7)),
  the full chain-rule equivalence theorems (for arbitrary $Y_{\mathrm{ref}} > 0$ and normalized
  $Y_{\mathrm{ref}} = 1$), and an unconditional 2D non-degenerate PDE witness on $\mathbb{R}^2$.
- **Section 3 (One-dimensional fronts, travelling wave ODE reduction, and conservation laws)**:
  Formalization of the 1D boundary and initial conditions (Equations (8a)–(8b)), the travelling wave
  ansatz $\xi = x - ct$ (Equation (9)), reduction of the cumulative ignition indicator to
  $\mathbbm{1}(\{\xi \le 0\})$ (for both $[0, t]$ history on $x \ge 0$ and full-line $(-\infty, t]$
  history), two-way equivalence between the PDE and the transformed second-order travelling wave
  ODE system (Equations (10)–(11)), the total thermal energy integral
  $z(\xi) = \frac{1}{c}\int_\xi^\infty U(\tilde{\xi})\,d\tilde{\xi}$ and Fundamental Theorem of
  Calculus identity $c z' = -U$ (Equation (12)), split-domain conservation of the first integral
  $K(U)U' + (c - w)U + c h z + \frac{c}{\gamma}V = D$ across $\xi = 0$ (Equation (13)), asymptotic
  evaluation $D = \frac{c}{\gamma}$ and $z(-\infty) = \frac{1}{\gamma h}(1 - r)$ (Equation (14)),
  and two-way equivalence with the three-component semi-autonomous dynamical system with
  split-domain Carathéodory regularity `IsSplitTWODESolution` (Equations (15)–(16)).
- **Section 3 & Section 4 (Equilibria, necessary condition $h < 1$, directional symmetry, Claim 1,
  Algorithm 1, and unconditional existence witness)**: Complete characterization of the equilibrium
  manifold of System (15), split-domain conservation of $V(\xi)\exp(\gamma z(\xi))$ on $\xi \le 0$,
  derivation of $r \in (0, 1)$, $z(0) > 0$, and the transcendental identity
  $r \exp(\frac{1-r}{h}) = \exp(\gamma z(0))$, unconditional proofs of the necessary condition
  $h < 1$ (and non-existence for $h \ge 1$) and wave-speed positivity $c > 0$, spatial reflection
  symmetry $(x, w, c) \mapsto (-x, -w, -c)$ of the 1D PDE, formalization of Claim 1 (which the
  source paper states without proof as a summary of future work, `draft.tex:331–334, 545`) as the
  symmetry-consistent `Prop` predicate `ADRPFTravellingWaveClaim` alongside unconditional
  refutations of its literal ODE sign phrasing (`LiteralClaim1ODE`), properties of the Algorithm 1
  shooting objective $d_c$ plus existence and uniqueness of the closed-form ahead-of-front decaying
  trajectory on $[0, \infty)$ for $K \equiv 1$, and an unconditional non-degenerate travelling wave
  solution witness (`exists_nondegenerate_travellingWave_constK`) for $w = c = \gamma = 1$,
  $K \equiv 1$, and $h \in (0, 1)$. Empirical finite-element (FEM / Strang splitting) and
  fourth-order Runge-Kutta numerical plots and tables in Section 4 are outside the scope of
  deductive proof.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 definitions (Eqs. (1)–(7)) | `Papers/arxiv_2401_17468/Defs.lean` | `thermalDiffusivity`, `psi0`, `ignitedSet`, `psi2`, `linearArrhenius`, `psi2Linear`, `refTime`, `refLength`, `scaledConvection`, `scaledWind`, `scaledGamma`, `scaledDiffusivity`, `divergence`, `DimensionalADREquationND`, `DimensionlessADRPFPDE_ND_withYref`, `DimensionlessADRPFPDE_ND`, `DimensionalADREquation`, `DimensionlessADRPFPDE` |
| Sections 3–4 definitions (Eqs. (8)–(16), Claim 1, Algorithm 1) | `Papers/arxiv_2401_17468/WaveDefs.lean` | `PDEInitialBoundaryConditions`, `waveCoord`, `twAnsatz`, `TransformedTWODE`, `TransformedTWBoundary`, `thermalEnergy`, `firstIntegral`, `TravellingWaveODESystem`, `IsSplitTWODESolution`, `TravellingWaveODEBoundary`, `IsODEEquilibrium`, `spatialReflect`, `ExistsForwardTW`, `ExistsBackwardTW`, `LiteralClaim1ODE`, `ADRPFTravellingWaveClaim`, `equilibriumSqDist`, `shootingDistance`, `aheadShootingU`, `aheadShootingZ` |
| Section 2 proofs (Eqs. (1)–(7)) | `Papers/arxiv_2401_17468/ADRModel.lean` | `thermalDiffusivity_pos`, `biomass_antitone_of_nonneg_psi`, `biomass_exp_decay_of_antideriv`, `psi0_le_psi2`, `psi0_lt_psi2_in_cooling_tail`, `divergence_eq_deriv_real`, `dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND_withYref`, `dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND`, `dimensionalADREquation_iff_dimensionlessADRPFPDE`, `yref_ne_one_counterexample`, `benchmark_scaledGamma_val` |
| Section 3 proofs (Eqs. (8)–(16)) | `Papers/arxiv_2401_17468/TravellingWaveODE.lean` | `dimensionlessIgnitedSet_indicator_eq_Iic_of_tw`, `fullTimeIgnitedSet_indicator_eq_Iic_of_tw`, `dimensionlessIgnitedSet_neg_x_counterexample`, `dimensionlessADRPFPDE_iff_transformedTWODE`, `transformedTWBoundary_implies_PDEInitialBoundaryConditions`, `hasDerivAt_thermalEnergy`, `firstIntegral_eq_const`, `firstIntegral_const_eq_div`, `thermalEnergy_limit_atBot`, `transformedTWODE_of_travellingWaveODESystem_of_ne`, `dimensionlessADRPFPDE_of_isSplitTWODESolution` |
| Section 3 analysis (Equilibria, $h < 1$, Symmetry, Claim 1) | `Papers/arxiv_2401_17468/ShootingAndSymmetry.lean` | `isODEEquilibrium_iff`, `fuelExpThermal_eq_on_Iic`, `fuel_heat_transcendental_identity`, `residualFuel_mem_Ioo_of_isSplitTWODESolution`, `h_lt_one_of_travellingWaveODE`, `h_lt_one_of_nonneg_travellingWaveODE`, `no_nonneg_existsForwardTW_of_one_le_h`, `wave_speed_pos_of_travellingWaveODE`, `not_differentiableAt_V_zero_of_isSplitTWODESolution`, `dimensionlessADRPFPDE_spatialReflect`, `no_nonneg_splitTWODE_of_c_neg`, `not_literalClaim1ODE_of_nonneg`, `symmetric_speeds_sum_zero` |
| Section 4 (Algorithm 1 shooting solver) | `Papers/arxiv_2401_17468/ShootingAlgorithm.lean` | `equilibriumSqDist_eq_zero_iff`, `shootingDistance_nonneg`, `shootingDistance_eq_zero_of_boundary`, `aheadShootingProfile_solves_ODE_on_Ioi`, `aheadShootingProfile_boundary_props`, `aheadShootingProfile_unique_on_Ici` |
| Joint-hypothesis non-vacuity witnesses | `Papers/arxiv_2401_17468/ExistenceWitness.lean` | `exists_nondegenerate_travellingWave_constK`, `exists_nondegenerate_dimensional_and_dimensionless_ADR_ND` |

## Formalization Notes

1. **Biomass reference scale $Y_{\mathrm{ref}}$ in Equation (7) (`draft.tex:159, 202–212`, `arXiv:2401.17468`)**:
   Substituting $v = Y / Y_{\mathrm{ref}}$ with $t_{\mathrm{ref}} = C / (A \Lambda H)$ and
   $L_{\mathrm{ref}} = \sqrt{k / (\rho_0 A \Lambda H)}$ into Equation (1) yields the reaction term
   $Y_{\mathrm{ref}} u v \mathbbm{1}(\bigcup_{0 \le \tau \le t} \{u(\tau) \ge 1\})$ in Equation
   (7a), which matches Equation (7a) verbatim when $Y_{\mathrm{ref}} = 1$ (as used in Section 4,
   `draft.tex:450`). We prove a counterexample at $Y_{\mathrm{ref}} = 2$ showing Equation (7) fails
   for $Y_{\mathrm{ref}} \ne 1$ under all standing positivity hypotheses
   (`Papers.arxiv_2401_17468.yref_ne_one_counterexample`), the sharp general equivalence retaining
   $Y_{\mathrm{ref}} > 0$
   (`Papers.arxiv_2401_17468.dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND_withYref`),
   and the $Y_{\mathrm{ref}} = 1$ specialization matching Equation (7) verbatim
   (`Papers.arxiv_2401_17468.dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND`).

2. **Ignition history domain $[0, t]$ vs $(-\infty, t]$ for travelling waves (`draft.tex:210–211, 288–296`, `arXiv:2401.17468`)**:
   For a travelling wave $u(x, t) = U(x - ct)$ with $c > 0$, $U(0) = 1$, and $U(\xi) < 1$ on
   $\xi > 0$, a point $x < 0$ already crossed the front at $\tau = x / c < 0$; if $U$ has cooled
   below $1$ by $\tau = 0$, the $[0, t]$-history indicator $\mathbbm{1}(\bigcup_{0 \le \tau \le t}
   \{u(\tau) \ge 1\})$ vanishes at $(x, t)$ even though $\xi = x - ct \le 0$. We prove this
   counterexample (`Papers.arxiv_2401_17468.dimensionlessIgnitedSet_neg_x_counterexample`), the
   exact reduction on $x \ge 0$ for the $[0, t]$-history indicator
   (`Papers.arxiv_2401_17468.dimensionlessIgnitedSet_indicator_eq_Iic_of_tw`), and the global
   reduction on all $(x, t) \in \mathbb{R}^2$ for the full-line $(-\infty, t]$-history indicator
   (`Papers.arxiv_2401_17468.fullTimeIgnitedSet_indicator_eq_Iic_of_tw`).

3. **Split-domain regularity across the ignition interface $\xi = 0$ in System (15) (`draft.tex:311–320`, `arXiv:2401.17468`)**:
   Because $\mathbbm{1}(\{\xi \le 0\})$ jumps from $1$ to $0$ at $\xi = 0$, any continuous solution
   $(U, V, z)$ of System (15) on $\mathbb{R} \setminus \{0\}$ with $c \ne 0$, $\gamma \ne 0$,
   $U(0) = 1$, and $V(\xi) = 1$ on $\xi > 0$ has right derivative $V'_+(0) = 0$ and left derivative
   $V'_-(0) = \gamma / c \ne 0$, hence cannot be differentiable at $\xi = 0$
   (`Papers.arxiv_2401_17468.not_differentiableAt_V_zero_of_isSplitTWODESolution`). Accordingly,
   `Papers.arxiv_2401_17468.IsSplitTWODESolution` formalizes the natural Carathéodory
   split-domain regularity (continuity of $U, V, z$ on $\mathbb{R}$, differentiability and Equations
   (15a), (15c) on $\mathbb{R}$, and differentiability of $V$ with Equation (15b) on
   $\mathbb{R} \setminus \{0\}$), under which the first integral (Equation (13)), the
   $V(\xi)\exp(\gamma z(\xi))$ invariant, and all downstream results hold rigorously.

4. **Sign convention and zero-wind sum in Claim 1 (`draft.tex:333–334, 336, 452, 511`, `arXiv:2401.17468`)**:
   Claim 1 (`draft.tex:333–334`) literally writes that for $w \in [0, \bar{w})$, System (15)–(16)
   admits solutions with both $c = c_+ > 0$ and $c = c_- < 0$ satisfying $c_+ + c_- > 0$. In the
   fixed orientation $\xi = x - ct$ of System (15)–(16), however, $U \ge 0$ with $h, \gamma > 0$
   forces $c > 0$ (`Papers.arxiv_2401_17468.wave_speed_pos_of_travellingWaveODE`), refuting
   direct $c_- < 0$ solutions (`Papers.arxiv_2401_17468.no_nonneg_splitTWODE_of_c_neg`,
   `Papers.arxiv_2401_17468.not_literalClaim1ODE_of_nonneg`); as explained later in the paper
   (`draft.tex:336, 511`), backward waves with $c_- < 0$ correspond to forward solutions under
   spatial reflection $(x, w, c) \mapsto (-x, -w, -c)$. Furthermore, at $w = 0$ this reflection
   symmetry gives $c_+ + c_- = 0$ rather than strict $> 0$
   (`Papers.arxiv_2401_17468.symmetric_speeds_sum_zero`, consistent with `draft.tex:452` and
   Table 1). Both the literal statement (`LiteralClaim1ODE`, disproved) and the symmetry-consistent
   statement (`ADRPFTravellingWaveClaim`, using `ExistsBackwardTW` and $0 < w \to c_+ + c_- > 0$)
   are formalized.
