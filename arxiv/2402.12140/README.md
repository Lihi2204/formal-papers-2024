# arXiv:2402.12140 Formalization (`Papers.arxiv_2402_12140`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Daniel Doehring, Gregor J. Gassner, and Manuel Torrilhon,
*Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations*
(`arXiv:2402.12140v4`, `manuscript.tex`).

## Formalization Notes

Each statement discrepancy below records (1) the exact source location in
`manuscript.tex`
(`arXiv:2402.12140v4`), (2) a counterexample explanation, (3) a compiling Lean disproof under
`namespace Papers.arxiv_2402_12140`, and (4) the amended theorem or definition.

### Mathematical Statement Discrepancies in the Source Manuscript

#### 1. Sec. 3.1.1 Remark 1: Misidentified Real Pseudo-Extremum of $P_{S,1}^{\mathrm{Disk}}$
1. **Source location**: `manuscript.tex`, Section 3.1.1, Remark 1
   (lines 465–470; cf. Eq. `eq:ChebyExtremrePointsReal`, line 414).
2. **Counterexample**: For even $S \ge 2$, the paper claims the unique purely real pseudo-extremum
   of $P_{S,1}^{\mathrm{Disk}}(z) = (1 + z/S)^S$ is $\widetilde{r}_0 = -S$. At $z = -S$, however,
   $P_{S,1}^{\mathrm{Disk}}(-S) = 0$, which has modulus $0 \neq 1$: $-S$ is the center of the
   stability disk, not on $\partial\mathcal{S}$ and not a root of $\widetilde{P}_{S-1}$. The index
   $j = 0$ yields $x_0 = 0$ (excluded because $P(0) = 1$), and the actual unique purely real
   pseudo-extremum is $x_{S/2} = -2S$, where $P_{S,1}^{\mathrm{Disk}}(-2S) = (-1)^S = 1$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_remarkOne_even_diskStabilityPolyOne`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L821)).
4. **Formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.filter_im_eq_zero_diskPseudoExtrema_even`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L629)),
   `Papers.arxiv_2402_12140.NumericalAnalysis.realFactorizedStabilityPoly_diskPseudoExtrema_one`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L785)), and
   `Papers.arxiv_2402_12140.NumericalAnalysis.mem_roots_lowerDegreePoly_diskPseudoExtrema_one_mem_stabilityBoundaryPoly`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L805)).

#### 2. Sec. 3.1.2 Remark 2: Misidentified Real Pseudo-Extremum of $P_{S,2}^{\mathrm{Disk}}$
1. **Source location**: `manuscript.tex`, Section 3.1.2, Remark 2
   (lines 498–500).
2. **Counterexample**: For even $S \ge 2$, the paper claims the unique purely real pseudo-extremum
   of $P_{S,2}^{\mathrm{Disk}}(z) = \frac{S-1}{S}\left(1 + \frac{z}{S-1}\right)^S + \frac{1}{S}$
   is $\widetilde{r}_0 = -(S-1)$. In fact $P_{S,2}^{\mathrm{Disk}}(-(S-1)) = 1/S$, whose modulus
   $1/S \neq 1$ for $S \ge 2$ puts $-(S-1)$ strictly inside $\mathcal{S}$ rather than on
   $\partial\mathcal{S}$. The unique real pseudo-extremum is $-2(S-1)$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_remarkTwo_even_diskStabilityPolyTwo`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L1005)).
4. **Formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.filter_im_eq_zero_diskPseudoExtrema_even`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L629)),
   `Papers.arxiv_2402_12140.NumericalAnalysis.realFactorizedStabilityPoly_diskPseudoExtrema_two`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L949)), and
   `Papers.arxiv_2402_12140.NumericalAnalysis.mem_roots_lowerDegreePoly_diskPseudoExtrema_two_mem_stabilityBoundaryPoly`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L970)).

#### 3. Sec. 4.4 Eq. `eq:GeneralFormOrderConstraint`: Ordered-Tuple Overcounting & `1 = j_1`
1. **Source location**: `manuscript.tex`, Section 4.4,
   `eq:GeneralFormOrderConstraint` (lines 664–667).
2. **Counterexample**: The displayed formula writes `1 = j_1, j_2 \dots j_{k-1}` with
   `j_1 \neq j_2 \neq \cdots \neq j_{k-1}` instead of summing over unordered $(k-1)$-element
   subsets $1 \le j_1 < j_2 < \cdots < j_{k-1} \le S - 1$. Summing over ordered tuples of distinct
   indices overcounts the Vieta elementary symmetric coefficient by $(k-1)!$ for $k \ge 3$. For
   $S = 3, p = 3$ ($k = 3$) with roots $\widetilde{r}_{1,2} = (-3 \pm i\sqrt{15})/2$, the unordered
   2-subset sum evaluates to $1/6 = 1/3!$, whereas the ordered distinct-index sum gives
   $1/3 \neq 1/3!$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_generalFormOrderConstraint_counterexample`
   ([`StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean#L1409)).
4. **Formalization**:
   `Papers.arxiv_2402_12140.Polynomial.hasExpAccuracyOrder_realFactorized_iff_esymm`
   ([`StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean#L457)) and
   `Papers.arxiv_2402_12140.Polynomial.hasExpAccuracyOrder_realFactorized_fin_iff`
   ([`StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean#L478)), using `Multiset.esymm` and
   `Finset.powersetCard (k - 1) Finset.univ`.

#### 4. Sec. 8 Item 1: Overlapping Piecewise Branches for Burgers Riemann Initial Data
1. **Source location**: `manuscript.tex`, Section 8 Item 1
   (`item:BurgersNon`, line 1055).
2. **Counterexample**: Defines $u_0(x) = 1.5$ for $x < 0.5$ and $0.5$ for $x \ge 0$. On $[0, 0.5)$
   (e.g., $x = 1/4 \in [0, 1]$), both $x < 0.5$ and $0 \le x$ hold while $3/2 \neq 1/2$, making
   the specification inconsistent. The intended second branch is $x \ge 0.5$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_burgersRiemannIC_branch_overlap`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L451)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.burgersRiemannIC`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L443)), validated by
   `Papers.arxiv_2402_12140.NumericalAnalysis.burgersRiemann_rankineHugoniot`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L456)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.burgersRiemann_laxEntropy`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L461)).

#### 5. Sec. 9 Eq. `eq:alpha_beta_Splus`: Inaccurate `z` in Output Vector `\boldsymbol{\beta}_{S+1}`
1. **Source location**: `manuscript.tex`, Section 9,
   `eq:alpha_beta_Splus` (line 1192; cf. line 1338).
2. **Counterexample**: Prints $\boldsymbol{\beta}_{S+1} = (0 \dots 0\; z)$ instead of
   $(0 \dots 0\; 1)$ (as stated correctly on line 1338: $\alpha_{S+1,S} = 0$, $\beta_{S+1,S} = 1$).
   Using $z$ yields $R(z) = 1 + z^2 \widetilde{P}_{S-1}(z)$ with derivative $R'(0) = 0 \neq 1$; at
   $S = 2$ with $\widetilde{r}_1 = -2$ and fixed entry $r = 2$, the resulting tableau fails
   `HasExpAccuracyOrder 1`, whereas entry $1$ gives `HasExpAccuracyOrder 2`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_outBeta_z_vs_one`
   ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L833)).
4. **Formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.factorizedModifiedTableauOf`
   (`outBeta := Pi.single lastIdx 1`, [`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L420)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.factorizedModifiedTableauOf_stabilityFunction` /
   `Papers.arxiv_2402_12140.NumericalAnalysis.factorizedModifiedTableauOf_isOrderTwo`
   ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L731),
   [`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L800)).

#### 6. Sec. 9 Eq. `eq:IntermediateTwoSubstage`: Missing `\Delta t` in Intermediate Stage Update
1. **Source location**: `manuscript.tex`, Section 9,
   `eq:IntermediateTwoSubstage` (line 1203).
2. **Counterexample**: Line 1203 writes $\boldsymbol{Y}_k = \boldsymbol{Y}_{k-1} +
   \beta_{k,k-1}^{(j)} \boldsymbol{F}(\boldsymbol{Y}_{k-1})$, omitting $\Delta t$. On any
   nontrivial real vector space $E$ with $\boldsymbol{F} = \mathrm{id}$, $\Delta t = h = 2$,
   $b_{10} = 1$, $\mu = 1$ ($z = h\mu = 2$), this gives $y + b_{10}\boldsymbol{F}(y) = 2y \neq 3y =
   (1 + z b_{10})y$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_intermediateTwoSubstage_missing_dt`
   ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L906)).
4. **Formalization**: `ModifiedShuOsherTableau.stages` in
   [`ModifiedShuOsher.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/ModifiedShuOsher.lean),
   used in `Papers.arxiv_2402_12140.NumericalAnalysis.twoStage_linear_multiplier`
   ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L332)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.factorizedModifiedTableauOf_stabilityFunction`
   ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L731)).

#### 7. Sec. 10.1.2: Incorrect Manufactured Source Term for 2D Linearized Euler Equations
1. **Source location**: `manuscript.tex`, Section 10.1.2,
   lines 1461–1465 (for PDE `eq:2DLinEuler` and solution `eq:2DLinEuler_IC`).
2. **Counterexample**: Evaluating the 2D linearized Euler LHS on the printed solution
   $(\rho', u', v', p')$ at $(t, x, y) = (1/4, 1/4, 1/4)$ disagrees with the printed source
   $\boldsymbol{s}(t, x, y)$ in **every** component $i \in \{0, 1, 2, 3\}$ (rows 0 and 3 omit
   $-2\sin(2\pi t)\sin(2\pi y)$; row 1 has the opposite sign; row 2 omits
   $2\cos(2\pi t)\cos(2\pi y)$ and flips the $\sin$ term).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_linearizedEulerSource_counterexample`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L416)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.linearizedEulerRepairedSource`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L340)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.linearizedEuler_repairedSource_eq`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L365)).

#### 8. Sec. 10.2.2: Inaccurate Density Factor in 2D Compressible Euler Total Energy
1. **Source location**: `manuscript.tex`, Section 10.2.2, line 1632
   (contradicting Appendix B line 1922).
2. **Counterexample**: Line 1632 prints $E = \rho\left(\frac{p}{\gamma - 1} +
   \frac{1}{2}(v_x^2 + v_y^2)\right)$, multiplying $p/(\gamma - 1)$ by $\rho$. At
   $(\rho, v_x, v_y, p, \gamma) = (2, 0, 0, 1, 7/5)$, the printed formula produces $E = 5$ instead
   of $5/2$, so recovering pressure via App. B's EOS yields $2 \neq 1$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_eulerTotalEnergy_eos_mismatch`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L778)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.eulerTotalEnergyStd`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L760)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.eulerPressureFromConserved`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L768)), proving exact inversion for all $\gamma \neq 1$
   and used in `Papers.arxiv_2402_12140.NumericalAnalysis.isovortex_repaired_solves_compressibleEuler`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L1106)).

#### 9. Sec. 10.2.2: Radial Instead of Rotational Velocity Field in Isentropic Vortex Advection
1. **Source location**: `manuscript.tex`, Section 10.2.2
   (`subsec:2DCEEIsentropicVortexAdv`, line 1660).
2. **Counterexample**: Prints $\boldsymbol{v} = \boldsymbol{v}_\infty + \frac{I g}{2\pi R}
   \boldsymbol{c}$ (purely radial perturbation $(c_x, c_y)$ instead of rotational $(-c_y, c_x)$).
   Evaluating the compressible Euler continuity residual at $(t, x, y) = (0, 0, 0)$ yields a
   strictly positive residual $2\rho(0,0,0) \frac{I}{2\pi R} g(0,0,0) > 0$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_isovortex_radialVel_continuity`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L1025)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.isovortexRepairedVel`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L864)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.isovortex_repaired_solves_compressibleEuler`
   ([`PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean#L1106)), establishing exact vanishing of all 4 Euler
   conservation-law residuals on $\mathbb{R}^3$.

#### 10. Appendix A `sec:PECheby`: Swapped Outer Root Labels `\widetilde{r}_0` and `\widetilde{r}_{S/2}`
1. **Source location**: `manuscript.tex`, Appendix A, line 1789
   (contradicting lines 1784 and 1798).
2. **Counterexample**: Line 1789 labels the outer roots $\widetilde{r}_0 = -2S^2$ and
   $\widetilde{r}_{S/2} = 0$, whereas $\widetilde{r}_j = S^2(\cos(2j\pi/S) - 1)$ yields
   $\widetilde{r}_0 = 0$ (excluded from $\widetilde{P}_{S-1}$) and $\widetilde{r}_{S/2} = -2S^2$
   (multiplicity $1$ in the root multiset of $\widetilde{P}_{S-1}$ for even $S \ge 2$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_appendixA_rootLabels`
   ([`ShiftedChebyshev.lean`](Papers/arxiv_2402_12140/ShiftedChebyshev.lean#L446)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.chebyPosRealPart_zero`,
   `Papers.arxiv_2402_12140.NumericalAnalysis.chebyPosRealPart_half`
   ([`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L274),
   [`DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean#L278)), and
   `Papers.arxiv_2402_12140.NumericalAnalysis.count_chebyParabolicRoots_left_even`
   ([`ShiftedChebyshev.lean`](Papers/arxiv_2402_12140/ShiftedChebyshev.lean#L291)).

#### 11. Appendix B Item 3: Missing `0.5` Factor in Ideal MHD Kinetic Energy `e_v`
1. **Source location**: `manuscript.tex`, Appendix B Item 3
   (`item:MHD`, line 1885).
2. **Counterexample**: Defines $e_v \coloneqq \rho(v_1^2 + v_2^2 + v_3^2)$, omitting the kinetic
   energy factor $1/2$ (cf. $e_B \coloneqq 0.5(B_1^2 + B_2^2 + B_3^2)$ on the same line). On the
   smooth exact accelerating flow $\rho = 1, v = (1+t, 0, 0), p = 1 + t + t^2/2 - x, B = 0$, all
   8 ideal MHD equations hold identically on $\mathbb{R}^2$ under $e_v = \frac{1}{2}\rho|v|^2$,
   while $e_v = \rho|v|^2$ leaves energy residual $1 \neq 0$ at $(0, 0)$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2402_12140.NumericalAnalysis.erratum_mhd_ev_factor_counterexample`
   ([`AppendixBTestCases.lean`](Papers/arxiv_2402_12140/AppendixBTestCases.lean#L240)).
4. **Formalization**: `Papers.arxiv_2402_12140.NumericalAnalysis.mhdKinEnergyStd`
   ([`AppendixBTestCases.lean`](Papers/arxiv_2402_12140/AppendixBTestCases.lean#L144)) and
   `Papers.arxiv_2402_12140.NumericalAnalysis.mhd_alfvenWave_solves_equations`
   ([`AppendixBTestCases.lean`](Papers/arxiv_2402_12140/AppendixBTestCases.lean#L286)).

---

### Formal Domain Guards and Typographical Notes

- **Nonzero pseudo-extrema guard** (`w ≠ 0`):
  `Papers.arxiv_2402_12140.Polynomial.lowerDegreePoly` omits degree when a pseudo-extremum is
  $0$ (`0⁻¹ = 0`), witnessed by
  `Papers.arxiv_2402_12140.Polynomial.lowerDegreePoly_singleton_zero`
  ([`StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean#L238)),
  `Papers.arxiv_2402_12140.NumericalAnalysis.evenDegreePE_zero_collapse_witness`
  ([`EvenDegreeAlphaShape.lean`](Papers/arxiv_2402_12140/EvenDegreeAlphaShape.lean#L350)), and
  `Papers.arxiv_2402_12140.NumericalAnalysis.satisfiesTwoStageOrderConstraints_zero_junk`
  ([`MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean#L319)).
- **Domain of hull concavity**: The piecewise-linear hull interpolant
  `Papers.arxiv_2402_12140.NumericalAnalysis.hullInterpolant` is concave on $[x_0, x_{N+1}]$
  (`Papers.arxiv_2402_12140.NumericalAnalysis.concaveOn_hullInterpolant`,
  [`HullInterpolation.lean`](Papers/arxiv_2402_12140/HullInterpolation.lean#L525)), not on all of $\mathbb{R}$ due to
  constant tail extension, witnessed by
  `Papers.arxiv_2402_12140.NumericalAnalysis.not_concaveOn_univ_hullInterpolant_tent`
  ([`HullInterpolation.lean`](Papers/arxiv_2402_12140/HullInterpolation.lean#L555)).
- **Constraint-count degeneracy (Sec. 5.3, line 876)**: With too few spectral constraints
  ($\widetilde{M} \le N$), feasible timesteps are unbounded, formalized in
  `Papers.arxiv_2402_12140.NumericalAnalysis.not_bddAbove_isTimestepFeasiblePoly_two_one_singleton`
  ([`StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean#L1129)),
  `Papers.arxiv_2402_12140.NumericalAnalysis.not_bddAbove_isTimestepFeasiblePoly_one_of_card_le`
  ([`EvenDegreeAlphaShape.lean`](Papers/arxiv_2402_12140/EvenDegreeAlphaShape.lean#L506)), and
  `Papers.arxiv_2402_12140.NumericalAnalysis.not_bddAbove_isTimestepFeasiblePoly_two_singleton`
  ([`EvenDegreeAlphaShape.lean`](Papers/arxiv_2402_12140/EvenDegreeAlphaShape.lean#L548)).
- **Minor typographical slips in `manuscript.tex`**: line 434 (`j = 0, \dots, S/2` omits odd bound
  $(S-1)/2$); line 1204 prints $F(U_{k-1})$ for $F(Y_{k-1})$; line 1238 prints $\alpha_{j,l}$
  for $\alpha_{k,l}$; line 1246 prints $\|Q_j(z)\|$ for $|Q_k(z)|$; line 1654 prints $M^2$ for
  $\mathrm{Ma}_\infty^2$.

## Source & Attribution

- **Title**: *Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations*
- **Author(s)**: Daniel Doehring, Gregor J. Gassner, Manuel Torrilhon
- **Copyright**: Copyright © 2024 Daniel Doehring, Gregor J. Gassner, Manuel Torrilhon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12140 (`arXiv:2402.12140v4`); DOI: https://doi.org/10.1007/s10915-024-02478-5; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, construction, lemma, proposition,
theorem, corollary, and proof in `arXiv:2402.12140v4` (numerical solver timing benchmarks and
DGSEM simulation run tables are non-theorem empirical workflow reports):
- **External axiomatized theorems**: `0` (none).
- **Open conjectures / conditional hypotheses**: `0` (none).
- **`sorry` / `admit` / `native_decide`**: `0` (none).

## Module Inventory

### Reusable Library Module (`PaperLib`)
- [`PaperLib/NumericalAnalysis/TimeIntegration/ModifiedShuOsher.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/ModifiedShuOsher.lean)
  (`PaperLib.NumericalAnalysis.TimeIntegration.ModifiedShuOsher`):
  strictly lower-triangular nilpotency & finite Neumann inversion (`Matrix.IsStrictlyLower`),
  `ModifiedShuOsherTableau`, SSP CFL theorem and Butcher tableau equivalence, Ketcheson complex
  internal stability matrix & vector, perturbation amplification bounds, canonical 3-stage SSP-RK3
  witness, and non-SSP separation.

### Paper Formalization (`Papers/arxiv-2402.12140`)
- [`Papers/arxiv-2402.12140.lean`](Papers/arxiv_2402_12140/): umbrella module re-exporting all nine
  submodules under `namespace Papers.arxiv_2402_12140`.
- [`Papers/arxiv-2402.12140/StabilityPolynomial.lean`](Papers/arxiv_2402_12140/StabilityPolynomial.lean):
  lower-degree pseudo-extrema factorization (`Polynomial.lowerDegreePoly`,
  `Polynomial.factorizedStabilityPoly`, `Polynomial.realFactorizedStabilityPoly`), arbitrary-order
  Vieta/elementary-symmetric consistency constraints
  (`Polynomial.hasExpAccuracyOrder_realFactorized_iff_esymm`), matrix exponential stability bounds,
  quadrant reduction (`NumericalAnalysis.forall_im_nonneg_mem_stabilityRegionPoly_iff`), polynomial
  vs pseudo-extrema optimization equivalence (`NumericalAnalysis.optTimestepPoly_eq_optTimestepPE`),
  boundedness theorems, and formalization note counterexample
  `NumericalAnalysis.erratum_generalFormOrderConstraint_counterexample`.
- [`Papers/arxiv-2402.12140/DiskAndChebyshev.lean`](Papers/arxiv_2402_12140/DiskAndChebyshev.lean):
  proven disk-optimal polynomials `NumericalAnalysis.diskStabilityPolyOne`,
  `NumericalAnalysis.diskStabilityPolyTwo`, circular pseudo-extrema
  `NumericalAnalysis.diskPseudoExtrema`, equal-angle spacing
  (`NumericalAnalysis.diskPseudoExtrema_two_equal_angle_spacing`), `S = 12, 13` disk witnesses, and
  Remark 1 / Remark 2 formalization notes disproofs.
- [`Papers/arxiv-2402.12140/ShiftedChebyshev.lean`](Papers/arxiv_2402_12140/ShiftedChebyshev.lean):
  Appendix A shifted Chebyshev polynomials (`NumericalAnalysis.shiftedChebyshevPoly`),
  multiplicities of parabolic pseudo-extrema (`NumericalAnalysis.chebyParabolicRoots`),
  disk-to-parabolic projection correspondence, `S = 1, 2, 3` Chebyshev witnesses, and Appendix A
  swapped-label formalization note disproof (`NumericalAnalysis.erratum_appendixA_rootLabels`).
- [`Papers/arxiv-2402.12140/HullInterpolation.lean`](Papers/arxiv_2402_12140/HullInterpolation.lean):
  fixed-timestep convex monomial feasibility (`NumericalAnalysis.IsFeasibleMonomial`,
  `NumericalAnalysis.convex_setOf_isFeasibleMonomial`), asymptotically linear timestep scaling vs
  quadratic disk scaling (`NumericalAnalysis.tendsto_diskSecondOrder_rate`), and piecewise-linear
  concave hull interpolant (`NumericalAnalysis.hullInterpolant`,
  `NumericalAnalysis.concaveOn_hullInterpolant`) and arc-length interpolant
  (`NumericalAnalysis.hullArcCurve`).
- [`Papers/arxiv-2402.12140/EvenDegreeAlphaShape.lean`](Papers/arxiv_2402_12140/EvenDegreeAlphaShape.lean):
  even-degree optimization and feasibility problems (`NumericalAnalysis.IsFeasibleOptX`,
  `NumericalAnalysis.IsFeasibleOptXY`, `NumericalAnalysis.IsFeasibleFixedX`,
  `NumericalAnalysis.IsFeasibleFixedXY`), constraint-count degeneracy bounds, and alpha-shapes
  empty-disk/convex-hull limit (`NumericalAnalysis.IsAlphaEmptyDisk`,
  `NumericalAnalysis.IsAlphaExposedEdge`, `NumericalAnalysis.chevron_nonconvex_alpha_separation`).
- [`Papers/arxiv-2402.12140/OrderTwoConvergence.lean`](Papers/arxiv_2402_12140/OrderTwoConvergence.lean):
  linear stability polynomial `ButcherTableau.stabilityPoly`, explicit/node-consistent order-2
  equivalence (`ButcherTableau.hasExpAccuracyOrder_two_stabilityPoly_iff`), and full Banach-space
  $O(h^3)$ local truncation error and $O(h^2)$ global convergence to `TauCeti.flowOfLipschitz`.
- [`Papers/arxiv-2402.12140/MethodConstruction.lean`](Papers/arxiv_2402_12140/MethodConstruction.lean):
  internal round-off amplification sum & compact maximum factor
  (`ModifiedShuOsherTableau.internalAmpSum`, `ModifiedShuOsherTableau.maxInternalAmpFactor`),
  two-stage submethod constraints & factorized Shu–Osher realization
  (`NumericalAnalysis.factorizedModifiedTableauOf`), non-SSP theorem
  (`NumericalAnalysis.factorizedModifiedTableauOf_not_hasSSPCoeff`), Section 9 formalization notes disproofs, and
  5-stage / 4-stage negative-$\beta$ joint witnesses.
- [`Papers/arxiv-2402.12140/PDETestCases.lean`](Papers/arxiv_2402_12140/PDETestCases.lean):
  error metrics (`NumericalAnalysis.linftyErrorOn`, `NumericalAnalysis.weightedL1Error`), 1D
  advection Gaussian pulse, 2D linearized Euler equations and repaired source, inviscid/forced
  Burgers equations and non-SSP total-variation increase separation
  (`NumericalAnalysis.burgers_nonSSP_tv_increase_witness`), 2D compressible Euler isentropic
  vortex with repaired rotational velocity & total energy
  (`NumericalAnalysis.isovortex_repaired_solves_compressibleEuler`), and PDE formalization notes disproofs.
- [`Papers/arxiv-2402.12140/AppendixBTestCases.lean`](Papers/arxiv_2402_12140/AppendixBTestCases.lean):
  Appendix B 1D shallow water lake-at-rest equilibrium & setup, 1D ideal MHD equations, Alfvén wave
  (`NumericalAnalysis.mhd_alfvenWave_solves_equations`), 2D compressible Euler EOS consistency, and
  MHD kinetic energy factor formalization note disproof (`NumericalAnalysis.erratum_mhd_ev_factor_counterexample`).
- `## Formalization Notes`: documentation, compiling counterexamples, and
  repairs for all 11 source discrepancies plus domain guards and typographical notes.

## Source Correspondence Map

| Source Section / Label | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Sec. 2 (`sec:preliminaries`, `eq:OptProb`–`eq:OptProbConvex`, `eq:DefinitionLowerDegree`–`eq:PseudoExtremaSubsetStabBnd`) | Linear ODE exponential bounds, stability families & regions, lower-degree pseudo-extrema factorization & equivalence | `StabilityPolynomial.lean` |
| Sec. 3.1 (`sec:PEProvenOptimalStabPolys`, `thm:thm1`, Remark 1, Sec. 3.1.2, Remark 2) | First- and second-order disk polynomials, pseudo-extrema, equal arc-length spacing, Remark 1 & 2 disproofs | `DiskAndChebyshev.lean` |
| Sec. 4.1–4.4 (`sec:Formulation`, `eq:TimestepLinearScaling`, `eq:SecOrdConsConstr`, `eq:GeneralFormOrderConstraint`) | Complex-conjugate & quadrant reduction, linear scaling, Vieta/elementary symmetric order constraints & formalization note | `StabilityPolynomial.lean`, `HullInterpolation.lean` |
| Sec. 4.5–4.6, 5.1–5.3 (`subsec:EvenDegree`, `eq:PieceWiseLinearIntPol`, `eq:OptProbx`, `eq:OptProbxy`, `eq:FeasProbx`, `eq:FeasProbxy`) | Piecewise-linear concave hull interpolant, arc-length curve, even-degree optimization/feasibility & constraint-count degeneracy (`Ipopt` timings & solver flags in Sec. 5.3 / Alg. `alg:RootOpt` are non-theorem numerical workflow notes) | `HullInterpolation.lean`, `EvenDegreeAlphaShape.lean` |
| Sec. 7.1 (`subsec:AlphaShapes`, `eq:PieceWiseLinearIntPolAlphaShape`) | Alpha-shape empty-disk exposed edges, $\alpha \to 0$ convex-hull limit, non-convex chevron separation | `EvenDegreeAlphaShape.lean` |
| Sec. 8 Item 1 (`item:BurgersNon`), Sec. 10 (`sec:ResultsStrictlyConvexSpectra`), App. B (`app:SpectraSetup`) | 1D Advection, 2D Linearized Euler, Burgers & SSP TVD separation, 2D Compressible Euler vortex, 1D Shallow Water, 1D Ideal MHD, App. B IC/EOS checks (DGSEM numerical run tables are empirical simulation reports) | `PDETestCases.lean`, `AppendixBTestCases.lean` |
| Sec. 9 (`sec:Construction`, `subsec:InternalStabiliy`, lines 669, 1124) | Order-2 stability-polynomial equivalence & Banach convergence, modified Shu–Osher realization, internal stability amplification, non-SSP property, Section 9 formalization notes & witnesses (Table 2 grouping timings are empirical runs) | `ModifiedShuOsher.lean`, `OrderTwoConvergence.lean`, `MethodConstruction.lean` |
| Appendix A (`sec:PECheby`) | Shifted Chebyshev extreme points, parabolic pseudo-extrema multiplicities, swapped-label formalization note | `ShiftedChebyshev.lean` |
