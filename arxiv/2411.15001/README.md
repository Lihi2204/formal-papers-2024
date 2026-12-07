# A Positive- and Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gauthier Wissocq, Yongle Liu, and Rémi Abgrall, *A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions* (`arXiv:2411.15001`), built on Mathlib and shared compressible Euler / bordered-matrix-pencil infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Gauthier Wissocq, Yongle Liu, and Rémi Abgrall, *A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*, `arXiv:2411.15001` (DOI: [`10.1137/24m1712412`](https://doi.org/10.1137/24m1712412)).

Only compiled statements in `main.tex` (preceding `\end{document}` at line 1152) that fail literally as written under the paper's standing assumptions are listed below, each paired with a verified Lean counterexample on genuine admissible states/operators and the repaired formalization.

1. **Section 2.1 (Proposition 3, `main.tex` line 255): Bouchut subcharacteristic criterion omitted from proposition statement.**
   - **Location**: `main.tex`, Section 2.1, Proposition 3 (line 255).
   - **Note**: Under Section 2's standing exact-streaming convention $a^n \Delta t^n / \Delta x = 1$ (line 198), Proposition 3 states only that $\mathbf{u}^n \in \mathcal{G}$ and $1/2 \le \alpha < 1$ imply $\mathbf{u}^{n+1} \in \mathcal{G}$, omitting the subcharacteristic hypothesis $a^n \ge 2\lambda^n / (1 - \alpha)$ (Eq. (5)) used in line 275 of its proof. Without the subcharacteristic bound on $a^n$, the updated state $\mathbf{u}^{n+1}$ can leave $\mathcal{G}_2$ even when every stencil state lies in $\mathcal{G}_2$, $\alpha = 1/2$, and $a^n > 0$.
   - **Lean counterexample**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5FirstOrder_sub_bouchut_counterexample` (`Papers/arxiv-2411.15001/D2Q5Model.lean`) constructs an admissible 2D compressible Euler stencil ($\gamma = 5/3$, $\alpha = 1/2$, $a = 2$) where the center update reaches density $\rho = -1 < 0$.
   - **Formalized statement**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet` (`Papers/arxiv-2411.15001/D2Q5Model.lean`) makes $0 < a$, $1/2 \le \alpha < 1$, and the local wave-speed bound $2\lambda \le (1 - \alpha)a$ explicit.

2. **Section 2.2 (Eq. (20) in Proof of Proposition 5, `main.tex` line 379): repeated stencil point in $A_d$.**
   - **Location**: `main.tex`, Section 2.2, Proof of Proposition 5, Eq. (20) (line 379).
   - **Note**: Line 379 prints
     $$A_d \mathbf{u}_{i,j} = \frac{1}{4}\left(\mathbf{u}_{i+1,j+1} + \mathbf{u}_{i-1,j+1} + \mathbf{u}_{i-1,j+1} + \mathbf{u}_{i-1,j-1}\right),$$
     repeating $\mathbf{u}_{i-1,j+1}$ in place of $\mathbf{u}_{i+1,j-1}$. Under that literal definition, both the Cayley–Hamilton identity in Appendix A (line 1050) and the 5-step finite-difference identity Eq. (19) (line 368) fail.
   - **Lean counterexamples**: `Papers.arxiv_2411_15001.VectorialLBM.not_d2q5CayleyHamilton_of_paperAd` and `Papers.arxiv_2411_15001.VectorialLBM.not_d2q5MultistepFDResidual_eq_zero_of_paperAd` (`Papers/arxiv-2411.15001/MultiStepConsistency.lean`) exhibit explicit D2Q5 moment and kinetic-evolution trajectories falsifying lines 1050 and 368 under the literal `d2q5AdPaperTypo`.
   - **Formalized statement**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5Ad`, `d2q5CayleyHamilton`, and `d2q5SecondOrder_multistep_fd` (`Papers/arxiv-2411.15001/MultiStepConsistency.lean`) use the symmetric diagonal stencil $\frac{1}{4}(\mathbf{u}_{i+1,j+1} + \mathbf{u}_{i-1,j+1} + \mathbf{u}_{i+1,j-1} + \mathbf{u}_{i-1,j-1})$.

3. **Appendix A (`main.tex` lines 1074 and 1078): column-5 operator $B$ instead of $B_y$ in row projections.**
   - **Location**: `main.tex`, Appendix A, lines 1074, 1078, and 1086.
   - **Note**: Both the 4th and 5th columns of $\mathbf{r}_1[\mathbf{A}^2 + (4A_a + 1)\mathbf{A}]$ and $\mathbf{r}_1[(4A_a + 1)\mathbf{A}^{-1} + \mathbf{A}^{-2}]$ are printed with the same operator $B = 4A_a - 2A_d - A_x - 1$, whereas direct expansion of $\mathbf{r}_1[\mathbf{A}^2 + (4A_a + 1)\mathbf{A}]$ yields $B_x = 4A_a - 2A_d - A_x - 1$ in column 4 and $B_y = 4A_a - 2A_d - A_y - 1$ in column 5. On general moment tuples $m$ where $m_3 \ne m_4$, the row projection fails literally (even though $m_3^{\mathrm{eq}} = m_4^{\mathrm{eq}}$ and $B_x + B_y = 2(3A_a - 2A_d - 1)$ restore Eq. (19)).
   - **Lean counterexample**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5Bx_ne_d2q5By_witness` (`Papers/arxiv-2411.15001/MultiStepConsistency.lean`) proves `d2q5Bx ≠ d2q5By` and exhibits `u, m` violating the printed column-5 identity.
   - **Formalized statement**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5MomTransitionOp_sq_add_row0`, `d2q5MomTransitionInvOp_sq_add_row0`, and `d2q5Bx_add_d2q5By` (`Papers/arxiv-2411.15001/MultiStepConsistency.lean`).

4. **Section 3.1 (Eq. (23), `main.tex` line 444): subscript `j - \alpha_k` breaks conservation.**
   - **Location**: `main.tex`, Section 3.1, Eq. (23) (line 444).
   - **Note**: Line 444 prints $\mathbf{u}_{k,i-\alpha_k,j-\alpha_k}^n$ instead of $\mathbf{u}_{k,i-\alpha_k,j-\beta_k}^n$ inside the non-equilibrium term. Because $x$-streaming shifts the second index by $\alpha_k$ instead of $\beta_k$, the collision-plus-streaming step fails to conserve total mass even on a $(2, 2)$-periodic grid.
   - **Lean counterexample**: `Papers.arxiv_2411_15001.VectorialLBM.not_conserved_d2q5NaiveBlendedStepPaperTypo` (`Papers/arxiv-2411.15001/BlendedScheme.lean`) proves total mass changes from $1$ to $2$ on a $(2, 2)$-periodic scalar distribution.
   - **Formalized statement**: `Papers.arxiv_2411_15001.VectorialLBM.d2q5NaiveBlendedStep`, `sum_Icc_d2q5NaiveBlendedMacroStep`, and `sum_Icc_d2q5NaiveBlendedMacroStep_periodic` (`Papers/arxiv-2411.15001/BlendedScheme.lean`).

5. **Section 3.3.1–3.3.4 (`main.tex` lines 586–596, 635, and 640): sub-state index swap and unguarded PP/RLMP limiter ordering near vacuum.**
   - **Location**: `main.tex`, Section 3.3.1 (lines 586–596), Section 3.3.3 (line 635), and Section 3.3.4 (line 640).
   - **Note**:
     - Lines 586–596 swap $(i, j)$ and $(i+1, j)$ (and $(i, j)$ and $(i, j+1)$) in the interval constraints on $\rho_{i+1/2,j}^{(1)}$ vs $\rho_{i+1/2,j}^{(2)}$ (and $\rho^{(3)}$ vs $\rho^{(4)}$); the true bounds $\mu_{i,j}^n \le \rho_{i+1/2,j}^{(1)} \le \nu_{i,j}^n$ and $\mu_{i+1,j}^n \le \rho_{i+1/2,j}^{(2)} \le \nu_{i+1,j}^n$ match the formulas on lines 600–612.
     - Line 635 prints $|\Delta F_{i,j+1/2}^{\rho,n}|$ in the denominator of $\theta_{i+1/2,j}^{\rho,n}$ and $x$-interface indices in the second formula.
     - Line 640 states $(\theta_{i+1/2,j}^{\rho,n})_{\mathrm{RLMP}} \le (\theta_{i+1/2,j}^{\rho,n})_{\mathrm{PP}}$ unguardedly with $\epsilon = 10^{-16} > 0$. Because PP subtracts $\epsilon$ whereas RLMP does not, the inequality can invert near vacuum when $\kappa^n \rho^* / |\Delta F^{\rho,n}| - \theta_{\mathrm{RLMP}} < \epsilon$.
   - **Lean counterexample**: `Papers.arxiv_2411_15001.ppDensityLimiter_lt_lmp_rlmp_near_vacuum_counterexample` (`Papers/arxiv-2411.15001/DensityLimiters.lean`) exhibits an everywhere $\mathcal{G}_2$-admissible 2D Euler distribution ($\gamma = 5/3$, $\alpha = 1/2$, $a = 12$, $\delta = 10^{-18}$, $\epsilon = 10^{-16}$) for which $\theta_{\mathrm{PP}} = 0 < \theta_{\mathrm{LMP}} < \theta_{\mathrm{RLMP}}$.
   - **Amended statements**: `Papers.arxiv_2411_15001.d2q5BoundSubStateX1_mem`, `d2q5BoundSubStateX2_mem`, `d2q5DensityLimiterX_hierarchy_zero` ($\epsilon = 0$), and the sharp threshold `d2q5RlmpDensityLimiterX_le_pp_iff` (`Papers/arxiv-2411.15001/DensityLimiters.lean`).

6. **Section 3.4 (Eq. (30), `main.tex` lines 649 and 662): missing $\rho > 0$ condition in Eq. (30) and factor-of-`2` omission in the denominator of $\varphi(w_1, w_2)$.**
   - **Location**: `main.tex`, Section 3.4, Eq. (30) (line 649) and line 662 (also the scaling note on line 683).
   - **Note**: Line 649 states only $\mathbf{u} \cdot \mathbf{w} > 0$ for all $w_1, w_2 \in \mathbb{R}$ as equivalent to pressure positivity / $\mathbf{u} \in \mathcal{G}_2$, omitting $\rho > 0$; on the vacuum-boundary state $(0, (0, 0), 1)$, $\mathbf{u} \cdot \mathbf{w} = 1 > 0$ holds everywhere while $\mathbf{u} \notin \mathcal{G}_2$. Line 662 writes $+\Delta F^E$ rather than $+2\Delta F^E$ in the denominator of $\varphi(w_1, w_2)$, inconsistent with $2|\Delta\mathbf{F} \cdot \mathbf{w}|$ and the $(3, 3)$ entry $2\Delta F^E$ of $\mathbf{A}$ on line 674.
   - **Lean counterexamples**: `Papers.arxiv_2411_15001.d2q5GqlVec_pos_not_mem_eulerAdmissibleSet_witness` (`Papers/arxiv-2411.15001/PressureGQL.lean`) and `Papers.arxiv_2411_15001.d2q5PressureGqlDenom_typo_witness` (`Papers/arxiv-2411.15001/NumericalBenchmarks.lean`).
   - **Amended statements**: `Papers.arxiv_2411_15001.mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec`, `eulerPressureOfCons_pos_iff_forall_d2q5GqlVec`, and `d2q5Gql_ratio_eq_bordered_ratio` (`Papers/arxiv-2411.15001/PressureGQL.lean`).

7. **Section 4.6 (`main.tex` lines 892–893; Figures `figs/Sedov.pdf`, `figs/Sedov_diag.pdf`): wording reversal ("Except" vs "At") and pressure/energy notation in Sedov initialization.**
   - **Location**: `main.tex`, Section 4.6, Sedov blast wave setup (lines 892–893).
   - **Note**: Line 892 sets all cells to ambient $(\rho, \mathbf{v}, p)_0 = (1, \mathbf{0}, e_{\min}/(\gamma - 1))$ (giving pressure $e_{\min}/(\gamma - 1)$ and internal energy $e_{\min}/(\gamma - 1)^2$, or intending $p_0 = (\gamma - 1)e_{\min}$ when $e$ denotes internal energy density), and then line 893 states *"Except the cell centered around $(0,0)$, we set $(\rho, \mathbf{v}, e)_0 = (1, \mathbf{0}, e_{\max}/(\gamma - 1))$"*, writing *"Except"* in place of *"At"* and substituting $e$ in the pressure slot. Literally read, line 893 assigns the high blast energy $e_{\max}/(\gamma - 1)$ to every exterior cell rather than the center cell at $(0, 0)$, contradicting the ambient exterior $\rho = 1$ in `figs/Sedov.pdf` and `figs/Sedov_diag.pdf` by more than $10^{16}$.
   - **Lean counterexample**: `Papers.arxiv_2411_15001.sedov_except_vs_center_energy_counterexample` (`Papers/arxiv-2411.15001/NumericalBenchmarks.lean`).
   - **Amended definitions**: `Papers.arxiv_2411_15001.sedovAmbientState` and `Papers.arxiv_2411_15001.sedovCenterState` (`Papers/arxiv-2411.15001/NumericalBenchmarks.lean`).

## Source & Attribution

- **Title**: *A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions*
- **Author(s)**: Gauthier Wissocq, Yongle Liu, Rémi Abgrall
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.15001 (`arXiv:2411.15001v1`); DOI: https://doi.org/10.1137/24m1712412; SIAM Journal on Scientific Computing
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Formalizes the compiled LaTeX source (`main.tex`, Sections 1–4 and Appendix A).
- **Exact scope of Section 4**: Section 4.1 (`sinusEntropyWave`) formalizes the exact traveling-wave solution, its continuous 2D compressible Euler PDE verification (`sinusEntropyWave_eulerPDE`), the wave-speed bound `4 * λ ≤ 10.7` justifying the constant kinetic speed `a = 10.7`, unconditional multi-step preservation on arbitrary periodic grids under dynamic `a^n = 4λ^n` (`sinusEntropyWave_combined_traj`) and at `a = 10.7` (`sinusEntropyWave_constSpeed_oneStep`, `sinusEntropyWave_constSpeed_traj`), and Sections 4.2–4.9 formalize the exact initial/boundary states and their admissibility, vacuum-degeneracy, Mach-number, and sound-speed properties; discrete convergence-order tables and floating-point simulation outputs (`figs/*`, Table 1) are outside scope.

## Module Mapping

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Supporting theory: 2×2-block bordered matrix pencils | `PaperLib/Analysis/Matrix/BorderedPencil.lean` | Schur complement, closed-form quadratic eigenvalues, spectral radius, Rayleigh minimization |
| Supporting theory: GQL, Rusanov, Euler Jacobian | `PaperLib/Analysis/CompressibleEuler/GQL.lean` | Wu–Shu GQL characterization, 1D Rusanov invariant-domain preservation, real-diagonalizable flux Jacobians |
| Sec. 1–2.1 (Ex. 1, Prop. 1–4) | `Papers/arxiv-2411.15001/D2Q5Model.lean` | D2Q5 Maxwellians, consistency, Bouchut monotonicity, first-order scheme, Rusanov convex preservation, CFL ≤ 1/4, Lax–Friedrichs FV form & conservation |
| Remark 1, Sec. 2.2 (Ex. 2, Prop. 6, Eq. (17)) | `Papers/arxiv-2411.15001/SecondOrderScheme.lean` | Characteristic integral formula, `α = 0` D2Q4 reduction, second-order scheme, FV flux form, canonical D2Q5 moment bijection |
| Sec. 2.2 (Prop. 5), Appendix A | `Papers/arxiv-2411.15001/MultiStepConsistency.lean` | Monolithic transition operator, Cayley–Hamilton identity, 5-step FD reformulation, Taylor consistency |
| Sec. 3.1–3.2 | `Papers/arxiv-2411.15001/BlendedScheme.lean` | Cell-centered ("naive") vs flux-limited blending, `u_5`-free update, FV conservation, 4-substate convex decomposition |
| Sec. 3.3 | `Papers/arxiv-2411.15001/DensityLimiters.lean` | PP, LMP, and RLMP density flux limiters, density bounds, sharp `ε` hierarchy & near-vacuum counterexample |
| Sec. 3.4 | `Papers/arxiv-2411.15001/PressureGQL.lean` | 2D GQL equivalence, bordered-pencil Rayleigh-quotient pressure limiter, invariant-domain preservation |
| Sec. 3 (Eq. (25)) | `Papers/arxiv-2411.15001/CombinedScheme.lean` | Combined `min(1, θ^ρ, θ^p)` limiters, hierarchy, one-step and `ℕ`-indexed multi-step admissibility |
| Sec. 3–4 setup | `Papers/arxiv-2411.15001/PeriodicTrajectory.lean` | Automatic wave-speed selection `a^n = 2β^nλ^n/(1-α)`, unconditional periodic multi-step trajectories, total periodic conservation |
| Sec. 4.1–4.9 | `Papers/arxiv-2411.15001/NumericalBenchmarks.lean` | Primitive-to-conservative map, §4.1 exact PDE & periodic trajectories, §§4.2–4.9 initial/boundary state admissibility and formalization notes witnesses |
| Umbrella module | `Papers/arxiv-2411.15001.lean` | Exports all nine paper formalization modules |
