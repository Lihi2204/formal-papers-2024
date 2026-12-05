# Higher Order Nonlinear Schrödinger Equation in Domains with Moving Boundaries (`arXiv:2406.18793`)

Lean 4 formalization of the mathematical results in `arXiv:2406.18793v1` (2024-06-26), constructed strictly inside `namespace Papers.arxiv_2406_18793` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Higher order nonlinear Schrödinger equation in domains with moving boundaries*
- **Author(s)**: Octavio Vera Villagrán (`Octavio V. Villagran`), Mauricio Sepúlveda Cortés (`M. Sepúlveda`), Rodrigo Véjar Asém (`R. Véjar Asem`), Raúl Nina Mollisaca
- **Copyright**: Copyright © 2024 Octavio Vera Villagrán, Mauricio Sepúlveda Cortés, Rodrigo Véjar Asém, Raúl Nina Mollisaca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18793 (`arXiv:2406.18793`, version `arXiv:2406.18793v1`, submitted 2024-06-26); DOI: https://doi.org/10.1002/mma.11000; source TeX `NSVV-Moving-HNLS-junio2024.tex` (compiled lines `1–1712` up to `\end{document}`; 304 trailing post-`\end{document}` lines excluded).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upfront Disclosures

- **Foundational axioms**: Every declaration in `Papers.arxiv_2406_18793` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on upstream canonical interval-Sobolev (`PaperLib.Analysis.Sobolev.IntervalComplex`), linear ODE (`PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier`), and implicit Grönwall (`PaperLib.Analysis.Numerical.ImplicitGronwall`) components.
- **Section coverage & explicit scope boundaries**: Formalizes Sections 1–5, Sections 6.1–6.4, and Appendix A from compiled lines `1–1712`.
  - **Section 3 `ε = 0` remarks (Remarks 3.2–3.4, lines `651–657`, `796–798`, `811–813`)**: Not formalized; global existence is established directly via time-reparametrized Rothe discretization rather than an `ε → 0` Galerkin regularization limit.
  - **Section 6.2 Picard iteration (`NumericalPicard`)**: Constructs an explicit threshold `dtMax > 0`, proves existence and uniqueness (`existsUnique_crankNicolsonStep_on_closedBall`) solving `IsCrankNicolsonStep` in `Metric.closedBall 0 (‖uCurr‖ + 1)`, and proves closed-ball invariance and linear convergence of Picard iterates (`existsUnique_crankNicolson_and_picard_convergence`). Note that `picardStepMap` acts on the full Euclidean grid `EuclideanSpace ℂ (Fin (M + 1))` (`ℂ^{M+1}`) rather than preserving the homogeneous subspace `X_M`, because `(cnLinearOp)⁻¹` does not preserve zero boundary coordinates of `X_M`. Moreover, for the repaired midpoint-drift scheme `IsMidpointDriftCNStep` in `NumericalStability`, only the mesh-independent CFL-governed discrete `L²` stability bound (`discreteL2Sq_le_of_isMidpointDriftCNStep`) is proved; no Picard fixed-point existence or uniqueness theorem is formalized for `IsMidpointDriftCNStep`.
  - **Section 6.4 truncation consistency (`NumericalConvergence`, `NumericalFullConvergence`, `NumericalFullErrata`)**: Proves `O(Δt + Δx²)` mesh-`L²` local truncation residual consistency under `IsC2TimeC5SpaceOn` for the interior-node residual `cnInteriorResidual` (`2 ≤ k ≤ M - 2`) and for the full-grid zero-extended Toeplitz residual `cnFullResidual` (`0 ≤ k ≤ M`) under additional `C³` endpoint regularity and order-`4` boundary vanishing at `{0, 1}` (inhabited on moving domains via `crankNicolson_full_truncation_nonvacuous`); without order-`4` boundary vanishing, full-grid consistency is refuted on smooth three-BC (`cubicCompat`) and eight-BC (`quarticBubble`) data in `NumericalFullErrata`. Consistent with Theorem 6.2 of the paper, only local truncation residual bounds are proved—global numerical scheme convergence (`‖u^n - u(·, t_n)‖₂ → 0`) is not established.
  - **Section 6.5 (lines `1447–1519`)**: Reports numerical simulations, figures, and Table 1 without formal theorems and is not part of the deductive formalization.
  - **Appendix A gauge bicontinuity (`GaugeAppendix`)**: Formalizes exact `σ = 0` spatial-slice and `L^p([0, T]; L²)` norm equality (`integral_rpow_norm_sq_fromAiryGauge`), `σ = 1` spatial-slice `H¹` membership equivalence (`isInH1Interval_fromAiryGauge_iff`) and both fixed-time and time-integrated `L^p([0, T]; H¹)` bounds on `TauCeti.IsInH1Interval` (`integral_rpow_h1IntervalSqNorm_*`), and `σ = 2` fixed-time and `L^p([0, T]; H²)` two-sided norm bounds restricted to `ContDiff ℝ 2` spatial slices (`h2IntervalSqNorm_*`, `integral_rpow_h2IntervalSqNorm_*`). Weak `H²` membership and general/fractional `σ ∉ {0, 1, 2}` are outside scope.
- **Statement discrepancies and repairs**: Several claims in `arXiv:2406.18793v1` require strengthened hypotheses, corrected signs/coefficients, or reformulation from eight boundary conditions to three boundary conditions; each discrepancy has a compiling Lean counterexample and repaired theorem documented in [Formalization Notes](#formalization-notes):
  1. **Three vs. eight boundary conditions and initial regularity (Sections 1, 2.2, 3)**: The third-order HNLS problem is overdetermined under eight homogeneous boundary conditions (`eightBC_quarticBubble_impossible`), and the fourth-order 8-BC eigenvalue problem vanishes identically (`eigenbasis_eightBC_regularized_eigenvalue_vanishes`); furthermore, arbitrary `H⁴(0, 1)` data need not be compatible (`const_one_h4_no_threeBC_sol`, `cubic_compat_h4_no_threeBC_sol`). Existence is proved for the three-boundary-condition formulation `HasThreeBC` (`u(0,t) = u(1,t) = u_x(1,t) = 0`) and compatible `C⁶` data via time reparametrization and the Rothe method (`ExistenceConvergence`, `GlobalWellPosedness`).
  2. **Exponential `L²` stability threshold (Section 5)**: The unguarded `e^{-t}` bound is refuted both linearly (`critLinSol`) and nonlinearly (`theorem51_nonlinear_exp_decay_erratum_counterexample`), and repaired under `0 < stabDecayRate α₀ β₀ γ χ ML` (`Stability`, `GlobalWellPosedness`).
  3. **Numerical scheme stability and consistency (Section 6.2–6.4)**: Literal matrix equation `esq_num` is refuted under nonzero forcing and on moving meshes (`NumericalStability`, `NumericalInstability`), `C²` spatial regularity fails consistency (`NumericalTaylor`), and zero-extended boundary stencils on `cnFullResidual` fail full-grid `O(Δt + Δx²)` consistency for general 3-BC (`cubicCompat`) and 8-BC (`quarticBubble`) data (`NumericalFullErrata`). Conservation, fixed-mesh bounds, a CFL-governed midpoint-drift scheme `IsMidpointDriftCNStep` (stability bound only, without a Picard existence theorem), interior `2 ≤ k ≤ M - 2` truncation consistency (`NumericalConvergence`), and full-grid truncation consistency under order-`4` boundary vanishing (`NumericalFullConvergence`) are proved, without global scheme convergence.
  4. **Chain-rule drift sign & Appendix A gauge signs (Section 2.1, Appendix A)**: Intermediate drift sign `+α' p` (`Basic`) and Appendix A initial phase `χ`, boundary trace variable, and `-i |u|² u` sign (`GaugeAppendix`) are corrected with explicit counterexamples and exact identities.

## Non-Vacuity on Moving Boundaries

The joint intended-domain witness [`intended_domain_movingThreeBCSol_nonvacuous`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L399) inhabits all hypotheses of moving-domain global well-posedness and exponential stability simultaneously with strictly time-varying boundaries `α(t) = sin(t)/100` and `β(t) = 1 + cos(t)/100`, nonzero dispersion `γ = χ = 1`, and smooth nonzero initial datum `witnessV0` (`quinticBubble` pullback), producing a unique nontrivial solution satisfying `0 < stabDecayRate`. Full-grid Crank–Nicolson truncation consistency is likewise inhabited on moving boundaries `α(t) = t`, `β(t) = t + 1` via [`crankNicolson_full_truncation_nonvacuous`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L865).

## Module Inventory & Section Mapping

| Module | Paper Section(s) & Labels | Main Mathematical Content |
| :--- | :--- | :--- |
| [`Papers/arxiv-2406.18793.lean`](Papers/arxiv_2406_18793/) | Umbrella export | Publicly re-exports all 30 modules in `Papers.arxiv_2406_18793`. |
| [`Basic.lean`](Papers/arxiv_2406_18793/Basic.lean) | Sec. 1–2.1 (labels `101`–`105`, `201`–`209`, `eq47`–`eq50`, `eq58`) | Moving domains, diffeomorphisms, coefficients `coeffB`/`coeffC`/`coeffL`/`coeffI`, PDE operators, 3-BC/8-BC predicates, weight `stabWeight`, polynomial witnesses. |
| [`SolutionSpaces.lean`](Papers/arxiv_2406_18793/SolutionSpaces.lean) | Sec. 2.1–2.2, 4–5 (labels `eq47`–`eq50`, `603`) | Classical cylindrical and moving solution spaces, pullback/pushforward equivalences, `IsH4Interval`, weighted `L²` multiplier identity. |
| [`TimeReparam.lean`](Papers/arxiv_2406_18793/TimeReparam.lean) | Sec. 3 | Time reparametrization `s = ∫ (β - α)⁻³` eliminating `coeffB` in the Rothe scheme. |
| [`RotheStep.lean`](Papers/arxiv_2406_18793/RotheStep.lean) | Sec. 3 | Linear third-order 3-BC ODE solver, `e^x`-weighted shooting uniqueness, and 1D Agmon/`H³` elliptic regularity. |
| [`ExistenceGronwall.lean`](Papers/arxiv_2406_18793/ExistenceGronwall.lean) | Sec. 3 | Time-reparametrized compatibility (`rotheInitVel`) and iterated derivative estimates. |
| [`ExistenceScheme.lean`](Papers/arxiv_2406_18793/ExistenceScheme.lean) | Sec. 3 | Construction of discrete Rothe time-step iterates on `[0, 1]`. |
| [`ExistenceEnergy.lean`](Papers/arxiv_2406_18793/ExistenceEnergy.lean), [`ExistenceStepB.lean`](Papers/arxiv_2406_18793/ExistenceStepB.lean), [`ExistenceElliptic.lean`](Papers/arxiv_2406_18793/ExistenceElliptic.lean), [`ExistenceStepC.lean`](Papers/arxiv_2406_18793/ExistenceStepC.lean), [`ExistenceEstimates.lean`](Papers/arxiv_2406_18793/ExistenceEstimates.lean) | Sec. 3 | Uniform `H³`, time-difference `D_τ`, and `C²`-spatial a priori bounds for the Rothe iterates. |
| [`ExistenceInterp.lean`](Papers/arxiv_2406_18793/ExistenceInterp.lean), [`ExistenceCompactness.lean`](Papers/arxiv_2406_18793/ExistenceCompactness.lean), [`ExistenceLimit.lean`](Papers/arxiv_2406_18793/ExistenceLimit.lean), [`ExistenceConvergence.lean`](Papers/arxiv_2406_18793/ExistenceConvergence.lean) | Sec. 3 | Piecewise-linear interpolants, Arzelà–Ascoli compactness, limit PDE system, and global `exists_classicalCylThreeBCSol`. |
| [`ExistenceErrata.lean`](Papers/arxiv_2406_18793/ExistenceErrata.lean) | Sec. 2.2, 3 (labels `eq47`–`eq50`, `305`–`eq55`) | Counterexamples for `u₀ ∈ H⁴(0, 1)`, 8-BC overdetermination, and 8-BC fourth-order eigenbasis vanishing. |
| [`Uniqueness.lean`](Papers/arxiv_2406_18793/Uniqueness.lean) | Sec. 4 (labels `501`–`eq60`) | `e^x`-weighted `L²` Grönwall uniqueness for cylindrical and moving 3-BC and 8-BC classical solutions. |
| [`Stability.lean`](Papers/arxiv_2406_18793/Stability.lean) | Sec. 5 (label `603`) | Sharp exponential `L²` decay under `0 < stabDecayRate`, critical eigenmode `critLinSol`, and nonlinear perturbation lower bound. |
| [`GlobalWellPosedness.lean`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean) | Sec. 2.2, 5 | Combined global well-posedness and stability (`existsUnique_classicalCylThreeBCSol_*`, `existsUnique_classicalMovingThreeBCSol_*`), moving-domain non-vacuity, and nonlinear Section 5 counterexample. |
| [`NumericalOperators.lean`](Papers/arxiv_2406_18793/NumericalOperators.lean) | Sec. 6.1–6.2 (label `esq_num`) | Subspace `X_M`, stencil operators, Toeplitz matrices, `IsLiteralEsqNumStep`, and `IsCrankNicolsonStep`. |
| [`NumericalPicard.lean`](Papers/arxiv_2406_18793/NumericalPicard.lean) | Sec. 6.2 (label `pto_fijo`) | Skew-Hermitian coercivity, `cnLinearOp` invertibility, explicit `dtMax > 0` Picard existence, uniqueness, and linear convergence on closed balls in `ℂ^{M+1}`. |
| [`NumericalStability.lean`](Papers/arxiv_2406_18793/NumericalStability.lean), [`NumericalInstabilitySetup.lean`](Papers/arxiv_2406_18793/NumericalInstabilitySetup.lean), [`NumericalInstabilityMode.lean`](Papers/arxiv_2406_18793/NumericalInstabilityMode.lean), [`NumericalInstability.lean`](Papers/arxiv_2406_18793/NumericalInstability.lean) | Sec. 6.3 (label `esq_num`) | Forcing and moving-mesh disproofs for `esq_num`, stationary conservation, fixed-mesh bounds, and CFL-stable `IsMidpointDriftCNStep`. |
| [`NumericalTaylor.lean`](Papers/arxiv_2406_18793/NumericalTaylor.lean), [`NumericalConvergence.lean`](Papers/arxiv_2406_18793/NumericalConvergence.lean), [`NumericalFullConvergence.lean`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean), [`NumericalFullErrata.lean`](Papers/arxiv_2406_18793/NumericalFullErrata.lean) | Sec. 6.4 | `C²` kink counterexample `c2KinkWitness`, interior (`cnInteriorResidual`) and order-`4` vanishing full-grid (`cnFullResidual`) `O(Δt + Δx²)` truncation consistency bounds, and full-grid boundary counterexamples (`cubicCompat`, `quarticBubble`). |
| [`GaugeAppendix.lean`](Papers/arxiv_2406_18793/GaugeAppendix.lean) | Appendix A (label `108`) | Airy dispersion-removal gauge transformation, `σ = 0` `L²` isometry, `σ = 1` `H¹` and `σ = 2` (`ContDiff ℝ 2`) `H²` slice and `L^p([0, T]; H^σ)` bounds, cylindrical Airy reduction, and sign/phase errata counterexamples. |

## Formalization Notes

All items below refer strictly to the compiled source of `arXiv:2406.18793` (`v1`, 2024-06-26),
`NSVV-Moving-HNLS-junio2024.tex`
within lines `1–1712` (stopping at `\end{document}`). Every discrepancy listed has a verified Lean
counterexample on canonical mathematical objects satisfying the standing hypotheses of the paper,
paired with the repaired theorem used in this formalization.

### 1. Section 2.1 (label `204`, lines `377–386`): Intermediate Advection Drift Sign

- **Source statement**: During the moving-to-cylindrical chain-rule computation on lines `377–386`
  (label `204`), the transformed drift coefficient is written as
  `L(ξ, τ) = +α'(τ) p(τ) + x (ln p(τ))'`, whereas line `400` states the true sign
  `L(x, t) = -α'(t) p(t) + x [ln p(t)]'`.
- **Lean counterexample**:
  [`Papers.arxiv_2406_18793.coeffL_sign_erratum_counterexample`](Papers/arxiv_2406_18793/Basic.lean#L294) exhibits
  `α(t) = t`, `β(t) = t + 1` at `x = 0, t = 0`, where the true chain-rule coefficient equals
  `coeffL α β 0 0 = -1` while `α'(0) p(0) + 0 · (ln p)'(0) = 1`.
- **Repaired formulation**:
  [`coeffL`](Papers/arxiv_2406_18793/Basic.lean#L250) and [`hasDerivAt_movingToCyl_fst`](Papers/arxiv_2406_18793/Basic.lean#L287) use the true
  chain-rule drift `-α'(t) p(t) - x (β'(t) - α'(t)) p(t) = -α'(t) p(t) + x (ln p(t))'`.

### 2. Section 2.2 & Section 3 (labels `eq47`–`eq50`, lines `454`, `479`): Compatibility and Regularity of Initial Data

- **Source statement**: Main Result 1 (line `454`) and the existence theorem of Section 3 (line
  `479`) assert existence of a classical solution for arbitrary `u₀ ∈ H⁴(0, 1)` without requiring
  homogeneous boundary compatibility or higher-order regularity at `t = 0`.
- **Lean counterexamples**:
  - [`Papers.arxiv_2406_18793.const_one_h4_no_threeBC_sol`](Papers/arxiv_2406_18793/ExistenceErrata.lean#L78) shows that
    `u₀ ≡ 1` belongs to `H⁴(0, 1)` (`isH4Interval_const_one`) yet admits no classical solution
    satisfying the Dirichlet condition `u(0, 0) = 0`.
  - [`Papers.arxiv_2406_18793.cubic_compat_h4_no_threeBC_sol`](Papers/arxiv_2406_18793/ExistenceErrata.lean#L125) shows
    that `cubicCompat x = x (1 - x)²` belongs to `H⁴(0, 1)` (`isH4Interval_cubicCompat`) and
    satisfies `u₀(0) = u₀(1) = u₀'(1) = 0` (`isThreeBCCompatible_cubicCompat`), yet admits no
    classical three-BC solution for `α ≡ 0, β ≡ 1`, arbitrary `γ : ℝ`, and `0 < χ`, because
    homogeneous boundary traces force `u_t(0, 0) = 0` and `(i χ u_{xxx} + γ u_{xx})(0, 0) = -4 γ + 6 i χ`
    has nonzero imaginary part `6 χ`, contradicting `(cubicCompat)'''(0) = 6`.
- **Repaired formulation**: Global existence
  ([`exists_classicalCylThreeBCSol`](Papers/arxiv_2406_18793/ExistenceConvergence.lean#L275),
  [`existsUnique_classicalCylThreeBCSol_on`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L191)) assumes `C⁶` initial
  data (`ContDiff ℝ 6 u₀`) together with initial compatibility `IsThreeBCCompatible u₀` and first
  time-step PDE compatibility `IsThreeBCCompatible (rotheInitVel α β γ χ u₀)` (established for
  order-`3`/`4` vanishing data in
  [`isThreeBCCompatible_rotheInitVel_of_vanish_four`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L110)).

### 3. Section 1, Section 2.2 & Section 3 (labels `101`, `eq49`–`eq50`, `eq53`–`eq54`, `305`–`eq55`, lines `210–211`, `449–450`, `475–485`): Eight Boundary Conditions and Eigenbasis Vanishing

- **Source statement**: Systems `101`, `eq49`–`eq50`, and
  `eq53`–`eq54` impose eight homogeneous boundary conditions
  `u = u_x = u_{xx} = u_{xxx} = 0` at both endpoints `x = 0` and `x = 1`, and Section 3 (lines
  `481–485`, labels `305`–`eq55`) expands approximations in an `L²(0, 1)` Hilbert basis
  `{g_j}` solving a fourth-order regularized eigenvalue problem with four vanishing conditions at
  `x = 0` (`g_j(0) = g_j'(0) = g_j''(0) = g_j'''(0) = 0`). (In passing, line `472` prints
  `Q = ∈ (0, 1) × (0, T)` and line `499` writes `h_j^N(0) = ⟨u₀, g_j⟩ = 0`.)
- **Lean counterexamples**:
  - [`Papers.arxiv_2406_18793.eightBC_quarticBubble_impossible`](Papers/arxiv_2406_18793/ExistenceErrata.lean#L428) shows
    that the smooth nontrivial datum `quarticBubble x = x⁴(1 - x)⁴` satisfies all eight boundary
    conditions at `t = 0` yet admits no classical eight-BC solution on `[0, 1] × [0, T]` for
    `α ≡ 0, β ≡ 1`, arbitrary `γ : ℝ`, and `0 < χ`, via an exponential Laplace multiplier contradiction.
  - [`Papers.arxiv_2406_18793.eigenbasis_eightBC_ode_vanishes`](Papers/arxiv_2406_18793/ExistenceErrata.lean#L802) and
    [`Papers.arxiv_2406_18793.eigenbasis_eightBC_regularized_eigenvalue_vanishes`](Papers/arxiv_2406_18793/ExistenceErrata.lean#L838)
    prove by Grönwall uniqueness on `Fin 4 → ℂ` that every `C⁴` solution of a linear fourth-order
    eigenvalue ODE vanishing to order `3` at `x = 0` is identically zero on `[0, 1]`, so no
    nontrivial `L²` basis of `305`–`eq55` eigenfunctions exists.
- **Repaired formulation**: The formalization establishes well-posedness for the three-boundary-condition
  system [`HasThreeBC`](Papers/arxiv_2406_18793/Basic.lean) (`u(0, t) = u(1, t) = u_x(1, t) = 0`, matching Section 6.5 line
  `1453` and Appendix A line `1700`) via time-reparametrized Rothe discretization
  ([`ExistenceConvergence`](Papers/arxiv_2406_18793/ExistenceConvergence.lean)), while also verifying uniqueness for any
  classical eight-BC solution should one exist ([`cylEightBCSol_eqOn_of_initial_eq`](Papers/arxiv_2406_18793/Uniqueness.lean),
  [`movingEightBCSol_eqOn_of_initial_eq`](Papers/arxiv_2406_18793/Uniqueness.lean)).

### 4. Section 2.2 & Section 5 (label `603`, lines `456–460`, `1181–1268`): Unguarded Exponential `L²` Decay

- **Source statement**: Main Result 3 (lines `456–460`) and the stability theorem in Section 5
  (lines `1181–1187`) claim `‖u(·, t)‖_{L²(0, 1)}² ≤ C e^{-t}` for all solutions without requiring
  positivity of the dispersive/dissipative coefficient balance (line `1258` assumes `C₁ > 0` and
  `C₂ > 0` unconditionally, and writes decay rate `1` independent of `C₁`).
- **Lean counterexamples**:
  - Linear mode: [`critLinSol_linear_pde`](Papers/arxiv_2406_18793/Stability.lean#L601) and
    [`critLinSol_l2SqNorm_const`](Papers/arxiv_2406_18793/Stability.lean#L587) construct an exact nontrivial time-periodic
    three-BC solution `critLinSol` to the linearized equation at `α ≡ 0, β ≡ 1, χ = 1, γ = 2√3 π`
    whose `L²` norm stays constant in time.
  - Nonlinear counterexample: [`theorem51_nonlinear_exp_decay_erratum_counterexample`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L536)
    (using [`l2SqNorm_sub_critLinSol_lower_bound`](Papers/arxiv_2406_18793/Stability.lean#L657) and
    [`exists_classicalCylThreeBCSol_bound`](Papers/arxiv_2406_18793/ExistenceConvergence.lean#L218)) proves that for every
    claimed constant `C_claim : ℝ`, there exist `T > 0`, smooth compatible nonzero data `u₀`, and a
    global classical three-BC solution `u` on `[0, 1] × [0, T]` with
    `C_claim ‖u₀‖_{L²}² e^{-T} < ‖u(·, T)‖_{L²}²`.
- **Repaired formulation**:
  [`cylThreeBCSol_l2SqNorm_exp_decay`](Papers/arxiv_2406_18793/Stability.lean#L274) and
  [`movingThreeBCSol_l2SqNorm_exp_decay`](Papers/arxiv_2406_18793/Stability.lean#L298) (synthesized in
  [`existsUnique_classicalCylThreeBCSol_exp_decay`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L209) and
  [`existsUnique_classicalMovingThreeBCSol_exp_decay`](Papers/arxiv_2406_18793/GlobalWellPosedness.lean#L307)) prove
  exponential decay with explicit rate `stabDecayRate α₀ β₀ γ χ ML / 4` under the threshold
  `0 < stabDecayRate α₀ β₀ γ χ ML`.

### 5. Section 6.2 & Section 6.3 (label `esq_num`, lines `1295`, `1306–1312`, `1370–1416`): Crank–Nicolson Matrix Equation and Discrete `L²` Stability

- **Source statements**:
  1. Line `1295` prints `i ξ p³(t_n) D_x³` (using `ξ` for `χ`) and omits a factor of `1/2` when
     expanding `I^n D u^n` into `esq_num` (lines `1306–1311`), where `D_x = ½ D` is replaced
     by `D` (`-2 Δt I^n D u^n`) and `-2 i Δt ξ p³(t_n) D³` appears with the same minus sign on both
     sides instead of `+` on the LHS and `-` on the RHS as in the midpoint Crank–Nicolson scheme.
     Line `1312` also prints `(2M + 1) × (2M + 1)` rather than `(M + 1) × (M + 1)` over `X_M ⊂ ℂ^{M+1}`,
     and line `1393` writes `p(t)/p'(t)` instead of `p'(t)/p(t)`.
  2. The stability theorem in Section 6.3 (lines `1370–1373`) asserts a homogeneous step bound
     `‖u^{n+1}‖₂² ≤ C(t) ‖u^n‖₂²` for solutions of `esq_num` even though nonhomogeneous
     boundary lifting retains forcing `J^{n+1/2}`, and evaluating the drift term at `u^n` (`I^n D u^n`)
     destroys skew-symmetry on moving domains so no mesh-independent `C(t)` exists as `M → ∞`.
- **Lean counterexamples**:
  - [`not_homogeneous_l2_bound_of_nonzero_forcing`](Papers/arxiv_2406_18793/NumericalStability.lean#L36) shows that when
    `u^n = 0` and forcing `J^{n+1/2} ≠ 0`, both `IsCrankNicolsonStep` and the literal equation
    `IsLiteralEsqNumStep` yield `0 < discreteL2Sq u^{n+1}`, refuting `‖u^{n+1}‖₂² ≤ C ‖u^n‖₂²`.
  - [`not_mesh_independent_bound_literal_esqNum`](Papers/arxiv_2406_18793/NumericalInstability.lean#L383) proves on the
    moving domain `α(s) = s`, `β(s) = s + 1` with `Δt = 1/2, J = 0` and any positive dispersion
    parameters `χ > 0, γ > 0` that for any candidate `C : ℝ`, there exist `M ≥ 5` and nonzero
    `uCurr, uNext ∈ X_M` solving `IsLiteralEsqNumStep` with `C ‖uCurr‖₂² < ‖uNext‖₂²`.
- **Repaired formulation**:
  [`discreteL2Sq_eq_of_isCrankNicolsonStep_stationary`](Papers/arxiv_2406_18793/NumericalStability.lean#L153) establishes exact
  norm conservation on stationary domains with `J = 0`;
  [`discreteL2Sq_le_of_isCrankNicolsonStep_inhomog`](Papers/arxiv_2406_18793/NumericalStability.lean#L237) and
  [`discreteL2Sq_le_of_isCrankNicolsonStep`](Papers/arxiv_2406_18793/NumericalStability.lean#L301) give fixed-mesh discrete
  `L²` bounds for `IsCrankNicolsonStep`; and
  [`discreteL2Sq_le_of_isMidpointDriftCNStep`](Papers/arxiv_2406_18793/NumericalStability.lean#L434) proves a mesh-independent
  CFL-governed `L²` growth bound when the advection drift is centered at `u^{n+1/2}` (stability
  bound only; no Picard existence theorem is proved for `IsMidpointDriftCNStep`).

### 6. Section 6.4 (lines `1418–1444`): Spatial Regularity and Boundary Stencil Consistency

- **Source statement**: The consistency theorem of Section 6.4 (lines `1418–1430`) forms the full-grid
  truncation residual `F^n` using the zero-extended Toeplitz matrices `D, D², D³`, assumes only
  `u ∈ C¹[(0, T), C²(Ω)]`, and asserts `‖F^n‖₂ ≤ C(Δt + Δx²)`.
- **Lean counterexamples**:
  - [`c2_insufficient_for_fdThird_consistency`](Papers/arxiv_2406_18793/NumericalTaylor.lean#L156) exhibits
    [`c2KinkWitness`](Papers/arxiv_2406_18793/NumericalTaylor.lean#L68) (`x ↦ max(0, x - 1/2)³`), which lies in `C²(ℝ)`
    (`contDiff_two_c2KinkWitness`) yet fails to be thrice differentiable at `x = 1/2` and has
    constant five-point third difference `fdThirdFun h c2KinkWitness (1/2) = 3` for all `h > 0`,
    ruling out even `O(h²)` consistency against the third derivative.
  - [`cnFullResidual_cubicCompat_not_consistent`](Papers/arxiv_2406_18793/NumericalFullErrata.lean#L45) proves that the
    smooth three-BC compatible profile `cubicCompat x = x(1 - x)²` satisfies [`IsC2TimeC5SpaceOn`](Papers/arxiv_2406_18793/NumericalConvergence.lean#L92)
    and the PDE with smooth forcing, yet evaluating the full-grid residual [`cnFullResidual`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L40)
    at `k = 1` gives `‖cnFullResidual ... 1‖ = (M + 1)² / 2` and `meshL2` divergence as `M → ∞`.
  - [`cnFullResidual_quarticBubble_not_consistent`](Papers/arxiv_2406_18793/NumericalFullErrata.lean#L210) shows that even the
    smooth eight-BC compatible datum `quarticBubble x = x⁴(1 - x)⁴` incurs `5 / M ≤ ‖cnFullResidual ... 0‖`
    at `k = 0` (`32 ≤ M`) due to missing ghost-node values, refuting `O(Δt + Δx²)`
    full-grid consistency at `Δt = M⁻²` unless fourth-order spatial derivatives also vanish at `{0, 1}`.
- **Repaired formulations**:
  - Interior nodes (`2 ≤ k ≤ M - 2`): [`crankNicolson_truncation_meshL2Sq_bound`](Papers/arxiv_2406_18793/NumericalConvergence.lean#L558)
    and [`crankNicolson_truncation_meshL2Sq_bound_homog`](Papers/arxiv_2406_18793/NumericalConvergence.lean#L620) establish
    `O(Δt + Δx²)` mesh-`L²` truncation consistency for [`cnInteriorResidual`](Papers/arxiv_2406_18793/NumericalConvergence.lean#L47)
    under joint `C²`-time and `C⁵`-space regularity [`IsC2TimeC5SpaceOn`](Papers/arxiv_2406_18793/NumericalConvergence.lean#L92).
  - Full grid (`0 ≤ k ≤ M`): [`crankNicolson_full_truncation_meshL2Sq_bound`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L744)
    and [`crankNicolson_full_truncation_meshL2Sq_bound_homog`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L811)
    establish `O(Δt + Δx²)` mesh-`L²` consistency for [`cnFullResidual`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L40)
    under `IsC2TimeC5SpaceOn`, `C³` regularity across `{0, 1}`, and order-`4` spatial vanishing at
    `x ∈ {0, 1}` (inhabited on moving domains in [`crankNicolson_full_truncation_nonvacuous`](Papers/arxiv_2406_18793/NumericalFullConvergence.lean#L865)). Global numerical convergence beyond local truncation consistency is not formalized.

### 7. Appendix A (lines `1678`, `1680`, `1697`): Gauge Initial Phase, Boundary Function, and Nonlinear Sign

- **Source statements**:
  1. Line `1678` writes `w(y, 0) = e^{-i (γ / 3) y} v₀(y)`, omitting the factor `χ` in `d₂ = γ / (3 χ)`
     from line `1667`.
  2. Line `1680` writes the shifted boundary conditions in terms of `v` at `(α̃(s), β̃(s))` rather
     than `w` at `(α̃(s), β̃(s))`.
  3. Line `1697` prints the reduced cylindrical equation as
     `u_t + χ p̃³(t) u_{xxx} - i Ĩ(x, t) u_x = |u|² u + i J̃(x, t)`, omitting `-i` on `|u|² u`
     (compare `w_s + χ w_{yyy} + i |w|² w = 0` on line `1671`).
- **Lean counterexamples & repaired identities**:
  - [`gauge_init_chi_erratum_counterexample`](Papers/arxiv_2406_18793/GaugeAppendix.lean#L327) verifies at `γ = 3, χ = 2, y = π, v ≡ 1`
    that `toAiryGauge 3 2 (fun _ _ ↦ 1) π 0 ≠ exp (-i (3/3) π)`.
  - [`hasMovingThreeBC_fromAiryGauge_iff`](Papers/arxiv_2406_18793/GaugeAppendix.lean#L370) gives the exact equivalence between
    moving three-BC traces of `v = fromAiryGauge γ χ w` on `(α, β)` and `w` on `(α̃, β̃)` (involving the
    gauge phase derivative shift `u_y(β̃) + i d₂ u(β̃)` when nonhomogeneous, and matching homogeneous
    three-BC traces).
  - [`airyCylOp_eq_zero_iff_rhs`](Papers/arxiv_2406_18793/GaugeAppendix.lean#L784) and
    [`airyCylOp_nonlinear_sign_erratum_counterexample`](Papers/arxiv_2406_18793/GaugeAppendix.lean#L818) establish the exact
    `-i |u|² u` RHS and refute the un-scaled `+ |u|² u` sign on the exact stationary solution `w(y, s) = e^{-i s}`.
