# Unisolver: Vibrating String Analytical Solution (`arXiv:2405.17527v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE Solvers*
- **Author(s)**: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen Wang, Mingsheng Long
- **Copyright**: Copyright © 2025 Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen Wang, Mingsheng Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17527 (`arXiv:2405.17527v5`, ICML 2025 camera-ready); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled mathematical results and analytical proofs of `arXiv:2405.17527v5` (`icml_2025_camara_ready.tex`, Zhou et al., 2025) in Lean 4, strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

- **Section 3.1 (Eqs. (1a)–(1c))**: Classical $C^2([0, T] \times [0, L])$ well-posedness and explicit three-term d'Alembert + Duhamel representation for the inhomogeneous 1D vibrating string Dirichlet initial-boundary value problem (Eqs. (1a)–(1c)).
- **Appendix F**: Odd $2L$-periodic spatial extensions $\Phi, \Psi, F$, upper-half-plane Cauchy formulation, characteristic-line operator splitting for the homogeneous zero-position problem, superposition decomposition $U = U_1 + U_2 + U_3$, the relations $U_1 = \partial_t S_\Phi$ and $U_3 = \int_0^t S_{F(\cdot,\tau)}(x, t-\tau)\,\mathrm{d}\tau$, odd $2L$-periodicity and lattice vanishing $U(kL, t) = 0$, necessity of all six endpoint compatibility conditions, and closed-form non-vacuity witnesses.

Sections 3.2–5 and the remaining appendices of the paper describe neural network transformer architectures, training pipelines, and empirical PDE benchmark evaluations (HeterNS, 1D PDEformer, 2D Mixed PDEs); those machine-learning experiments contain no mathematical theorems and lie outside the formalization scope.

## Modules and Main Results

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_17527/WaveOperators.lean` | Wave solution operators $S_\Psi, U_1, U_3, U$, characteristic-splitting integral identity, $U_1 = \partial_t S_\Phi$ relation, and $C^2$ Duhamel Cauchy verification (Appendix F) | `waveVelSolOp`, `wavePosSol`, `waveForceSol`, `waveCauchySol`, `lemma_integral_characteristic`, `wavePosSol_eq_deriv_waveVelSolOp`, `waveForceSol_pde_open`, `waveCauchySol_pde_open` |
| `Papers/arxiv_2405_17527/BoundaryForcing.lean` | Internal boundary-forcing decomposition helpers: speed-negation symmetry, linearity of wave operators, linear/cubic boundary profiles (`leftLinearProfile`, `leftCubicProfile`), and explicit reflected-characteristic Duhamel formulas (`boundaryVarSol`) | `waveCauchySol_abs_speed`, `leftLinearProfile`, `leftCubicProfile`, `waveCauchySol_left_const_eq`, `boundaryVarSol`, `waveCauchySol_left_var_eq` |
| `Papers/arxiv_2405_17527/BoundaryReduction.lean` | Internal spatial-reflection symmetries, Duhamel force integrability (`HasWaveForceInt`), additivity of `waveCauchySol`, and periodic-extension / PDE-bridge lemmas | `oddPeriodicExtend_reflect`, `waveCauchySol_reflect`, `HasWaveForceInt`, `waveCauchySol_add`, `isWave1DSolOn_Icc_of_open_hom` |
| `Papers/arxiv_2405_17527/VibratingString.lean` | Inhomogeneous Dirichlet IBVP Eqs. (1a)–(1c) (Section 3.1), odd $2L$-periodic forcing $F$, characteristic-splitting representation on $\mathbb{R} \times [0, T]$, upper-half-plane Cauchy existence/uniqueness, explicit analytical solution well-posedness (`theorem_understanding`, Appendix F) under minimal compatibility conditions, compatibility necessity, and non-vacuity witnesses | `IsVibratingStringSol`, `IsUpperHalfWaveSol`, `oddPeriodicForce`, `vibratingStringSol`, `vibratingStringSol_eq_formula`, `lemma_integral_on_Icc`, `vibratingStringSol_isUpperHalfWaveSol`, `eqOn_upperHalfWaveSol_of_isUpperHalfWaveSol`, `vibratingStringSol_isVibratingStringSol`, `eqOn_of_isVibratingStringSol`, `theorem_understanding`, `compatibility_of_isVibratingStringSol`, `vibratingString_nonvacuity_witness`, `vibratingString_boundaryForcing_nonvacuity_witness` |

## Formalization Notes

- **Classical regularity and minimal endpoint compatibility**: To obtain a classical $C^2([0, T] \times [0, L])$ solution to Eqs. (1a)–(1c), `vibratingStringSol_isVibratingStringSol` and `theorem_understanding` assume the standard regularity hypotheses ($\phi \in C^2([0, L])$, $\psi \in C^1([0, L])$, $f$ and $\partial_x f$ jointly continuous on $[0, T] \times [0, L]$), nondegeneracy ($0 < T$, $0 < L$, $a \neq 0$), and the minimal six endpoint compatibility conditions ($\phi(0) = \phi(L) = 0$, $\psi(0) = \psi(L) = 0$, $a^2 \phi''(0) + f(0, 0) = a^2 \phi''(L) + f(L, 0) = 0$, without requiring $f(0, t) = f(L, t) = 0$ or $\phi''(0) = \phi''(L) = 0$). Necessity of these exact six conditions is proved in `compatibility_of_isVibratingStringSol`. The global upper-half-plane Cauchy formulation `vibratingStringSol_isUpperHalfWaveSol` additionally assumes $\phi''(0) = \phi''(L) = 0$ and $f(0, t) = f(L, t) = 0$ so that the odd $2L$-periodic extensions $\Phi, F$ remain $C^2$ and $C^0_t C^1_x$ across the lattice $kL$; the general IBVP case reduces to the zero-endpoint case via an explicit five-piece linear/cubic boundary decomposition (`BoundaryForcing.lean`, `BoundaryReduction.lean`). Joint satisfiability is verified both for homogeneous endpoints (`vibratingString_nonvacuity_witness`) and for nonzero time-varying boundary forcing with $f(0, 1) \neq 0$, $f(1, 1) \neq 0$, and $\phi''(0) = \phi''(1) \neq 0$ (`vibratingString_boundaryForcing_nonvacuity_witness`).
- **Extended forcing in the Duhamel integral**: In the three-term solution formula (`vibratingStringSol_eq_formula`), the Duhamel integrand uses the odd $2L$-periodic extension $F = \mathrm{oddPeriodicForce}\,L\,f$ constructed in the Appendix F derivation (resolving the typographical shorthand $f(\xi, \tau)$ in the displayed integral).
- **Declaration naming**: Lean declaration names such as `theorem_understanding`, `lemma_integral_characteristic`, and `lemma_integral_on_Icc` correspond to the analytical solution derivation in Section 3.1 (Eqs. (1a)–(1c)) and Appendix F of `arXiv:2405.17527v5`.

## Upstream Reusable Foundations

The paper-independent odd $2L$-periodic extension construction and its $C^n$ endpoint-vanishing regularity theorem were built on top of `TauCeti.Analysis.PDE.Wave.DAlembert`, `PaperLib.Analysis.PDE.Wave1D.{Basic,Cone}`, `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`, and the newly added leaf:

- `PaperLib/Analysis/Calculus/PeriodicExtension/OddPeriodic.lean`: `PeriodicExtension.oddPeriodicExtend`, algebraic odd/periodic symmetries, and `PeriodicExtension.contDiff_oddPeriodicExtend` ($C^1$ / $C^2$ specializations).
