# Moving Null Curves and Integrability (`arXiv:2401.12841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Metin Gürses and Aslı Pekcan, *Moving null curves and integrability* (`arXiv:2401.12841v1`). Every compiled definition, integrability equation, AKNS hierarchy/conservation identity, surface geometry formula, KdV/MKdV soliton specialization, and Heisenberg spin reduction in Sections 2–8 is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `Nullcurves-January23-2024.tex` of Metin Gürses and Aslı Pekcan, *Moving null curves and integrability*, `arXiv:2401.12841v1`. Each discrepancy under the paper's stated assumptions has a formally verified counterexample and amended statement in `namespace Papers.arxiv_2401_12841`.

1. **Section 2, eq. (104), line 104 (sign in final Serret–Frenet equation)**:
   Eq. (104) prints $\frac{d\vec{b}_n}{ds} = +\tau_{N-2}\vec{n}$, whereas metric compatibility $\Lambda g + g \Lambda^T = 0$ (eqs. (83), (90)–(96), and eq. (141) for $N=3$) requires a minus sign: $\frac{d\vec{b}_n}{ds} = -\tau_{N-2}\vec{n}$ (or `-(τ (N - 3) • e 1)` for `e (N - 1)` in 0-indexed Lean).
   - *Formalization*: Amended in `hasDerivAt_nullFrenet_row_last`; refuted for general $N \ge 3$ whenever $\tau_{N-2} \ne 0$ in `erratum_sec2_last_frenet_sign`, and instantiated on a concrete $N=3$ null helix in `erratum_sec2_nullHelix_counterexample` (`MovingFrames.lean`).

2. **Section 3, line 155 (misprint in $D^{-1}$ formula for $f$)**:
   Line 155 prints $f = D^{-1}(\kappa h - \tau f)$, repeating $f$ in place of $g$ from the integrability equation $f_s = \kappa h - \tau g$ (eq. (153)).
   - *Formalization*: Demonstrated on a constant zero-curvature Darboux frame ($\kappa = \tau = g = h = 1$, $f = 0$, giving $0 \ne 1$) in `erratum_sec3_f_integrability_misprint` (`MovingFrames.lean`).

3. **Section 4, eqs. (271) and (282), lines 271 and 282 (sign conventions for Weingarten equation and mean curvature)**:
   Eq. (271) omits the minus sign in $\vec{N}_{,a} = -h_{ac} g^{ce} \vec{x}_{,e}$ while eqs. (277)–(278) match $-h_{ac} g^{ce} \vec{x}_{,e}$, and eq. (282) equates $+\frac{1}{2} g^{ab} h_{ab}$ with $\frac{\epsilon}{2}[(C_s/(\kappa C))_s - (\kappa/C)A - \tau + g/C] = -\frac{1}{2} g^{ab} h_{ab}$. Under $h_{ab} = -\vec{x}_{,a}\cdot \vec{N}_{,b} = \vec{x}_{,ab}\cdot \vec{N}$ and $\vec{N}_{,a} = -h_{ac} g^{ce} \vec{x}_{,e}$, the Weingarten mean curvature is $H_W = \frac{1}{2}\mathrm{tr}(W) = -\frac{1}{2} g^{ab} h_{ab} = -H$.
   - *Formalization*: Consistent formulas are proved in `nullSurface_weingarten_and_curvatures` and `nullSurface_curvatures_deriv`; both sign discrepancies are shown in `erratum_sec4_weingarten_sign`, `erratum_sec4_meanCurvature_sign`, and the concrete polynomial surface `erratum_sec4_concrete_witness` (`NullSurfaces.lean`).

4. **Section 5, eq. (302), line 302 (missing subscript in NLS formula for $A$)**:
   Eq. (302) prints $(C/\kappa)_s$ inside $A = \frac{1}{\kappa}[\tau C - (C/\kappa)_s + \kappa_s]$ instead of $(C_s/\kappa)_s$ from eq. (252).
   - *Formalization*: Amended in `IsMovingNullSurfaceAt.nls_A_B_eq` and refuted on a regular polynomial NLS surface at $(1, 0)$ in `erratum_sec5_nls_A_misprint` (`NullSurfaces.lean`).

5. **Section 6.1, eqs. (366)–(367), lines 366–367 (two misprints in expanded 5th-order KdV equation in $F$)**:
   The expanded form of $(D_s^4 - D_s D_t)\{F \cdot F\}_s / F^2 = 0$ prints an extra factor $F$ in $8 F F_{sss} F_s^2$ (correct: $8 F_{sss} F_s^2$) and prints $2 F F_s F_s$ in place of $2 F F_s F_{st}$.
   - *Formalization*: Amended in `kdv_expanded_F_iff` and refuted on the KdV one-soliton $F(s, t) = 1 + 2 e^{s+t}$ at $(0, 0)$ (where the printed expression evaluates to $256/27 \ne 0$) in `erratum_sec6_kdv_expanded_misprint` (`KdvSurfaces.lean`).

6. **Section 6.1, eq. (382), line 382 (coefficient factor in $h$)**:
   With $\tau_0 = 2$ and $\kappa = -2\partial_s^2(\ln F)$, eq. (382) prints $h = -\tau_0^2 \kappa = \frac{4}{F^2}[F F_{ss} - F_s^2]$ instead of $\frac{8}{F^2}[F F_{ss} - F_s^2]$.
   - *Formalization*: Amended in `kdvLogPotential_f_g_h_eq` and refuted on the regular KdV one-soliton surface at $(0, 0)$ in `erratum_sec6_kdv_h_misprint` (`KdvSurfaces.lean`).

7. **Section 6.1, eq. (384), line 384 (omitted factor $\frac{1}{2}$ in $A$)**:
   Because $\kappa = -2(F F_{ss} - F_s^2)/F^2$, substituting into $\left(\frac{1}{\kappa} C_s\right)_s$ inside eq. (346) gives a factor $\frac{1}{2}$ in front of $\left(\frac{F^2 C_s}{F F_{ss} - F_s^2}\right)_s$ inside $A$, which is omitted in eq. (384).
   - *Formalization*: Amended in `IsMovingNullSurfaceAt.kdvLogPotential_A_B_eq` and refuted on the regular KdV one-soliton surface in `erratum_sec6_kdv_A_misprint` (`KdvSurfaces.lean`).

8. **Section 6.1, eq. (397), line 397 (omitted $F^2$ denominator in $H$)**:
   Eq. (397) prints $\frac{2A}{C}(F F_{ss} - F_s^2)$ inside the mean curvature $H$, omitting $F^2$ in the denominator; the factor from $-\frac{\kappa}{C} A$ is $\frac{2A}{F^2 C}(F F_{ss} - F_s^2)$.
   - *Formalization*: Amended in `IsMovingNullSurfaceAt.kdvLogPotential_curvatures` and refuted on the regular KdV one-soliton surface in `erratum_sec6_kdv_H_misprint` (`KdvSurfaces.lean`).

9. **Section 6.1, eq. (400), line 400 (omitted factor in denominator of $K$)**:
   Eq. (400) prints $\frac{2 C_s}{C F}(3 F F_s F_{ss} - 2 F_s^3 - F^2 F_{sss})$ inside the Gauss curvature $K$, omitting $(F F_{ss} - F_s^2)$ from the denominator of $\frac{2 C_s}{C F (F F_{ss} - F_s^2)}(3 F F_s F_{ss} - 2 F_s^3 - F^2 F_{sss})$.
   - *Formalization*: Amended in `IsMovingNullSurfaceAt.kdvLogPotential_curvatures` and refuted on the regular KdV one-soliton surface in `erratum_sec6_kdv_K_misprint` (`KdvSurfaces.lean`).

10. **Section 6.2, eqs. (438) and (440), lines 438 and 440 (exponent and exponential factor in one-soliton $A$ and $C$)**:
    Eq. (438) omits the square on $(1 + e^{2\theta_1})$ in the denominator of $A = \frac{4 k_1^2 e^{2\theta_1}}{(1 + e^{2\theta_1})^2} - 8\alpha_0(t)$, and eq. (440) omits the factor $e^{2\theta_1}$ multiplying $(k_1^2 + 4\alpha_0(t))$ in the numerator of $C$ (note that $e^{2\theta_1}$ appears correctly in the denominator of eqs. (444)–(445)).
    - *Formalization*: Amended in `mkdvOneSoliton_ABC` and refuted on Example 1 parameters ($k_1 = 3/2, \alpha_0 = 1, \delta_1 = 0$: true $A(0,0) = -23/4$ vs. printed $-7/2$, and $C_{\mathrm{true}}(1,0) \ne C_{\mathrm{misprint}}(1,0)$) in `erratum_sec6_oneSoliton_A_C_misprints` (`MkdvOneSoliton.lean`).

11. **Section 6.2, line 499 (also Abstract line 47 and Introduction line 59: finite-time singularity claim for two-soliton $\kappa$ and Example 2)**:
    Line 499 states that the mean and Gauss curvatures of Example 2 ($k_1 = 1/4, k_2 = 2, \alpha_0 = 0, \delta_1 = \delta_2 = 0$) develop finite-$t$ singularities arising from singularities of the two-soliton curvature $\kappa$ in eq. (474). In fact, for all real parameters $(k_1, k_2, \delta_1, \delta_2)$ and all $(s, t) \in \mathbb{R}^2$, the denominator of eq. (474) equals $p^2 + r^2 \ge (e^{\theta_1} + e^{\theta_2})^2 > 0$, so two-soliton $\kappa$ is globally smooth on $\mathbb{R}^2$; furthermore, in Example 2 every term in the numerator and denominator of $\kappa$ is strictly positive, giving $\kappa(s, t) > 0$, $C(s, t) > 0$, and $\kappa(s, t)^2 + 2\alpha_0(t) > 0$ everywhere on $\mathbb{R}^2$, so $\kappa, C, H, K$ are all globally smooth (`ContDiff ℝ ⊤`). (For one-soliton solutions, by contrast, $\kappa^2 + 2 c$ can vanish when $\alpha_0(t) = c = -k_1^2/8 < 0$ along $\theta_1 = 0$.)
    - *Formalization*: Proved in `erratum_sec6_twoSoliton_global_smooth`, `mkdvExample2_props`, and `erratum_sec6_example2_no_singularities` (`MkdvTwoSoliton.lean`), alongside the one-soliton dichotomy `mkdvOneSoliton_dichotomy` (`MkdvOneSoliton.lean`).

12. **Section 7, line 517 ($B = 0$ claim for Heisenberg spin vector $\vec{S} = \vec{t}$)**:
    Line 517 states $B = 0$ when $\vec{S} = \vec{t}$ satisfies $\vec{S}_t = \vec{S} \times \vec{S}_{ss}$. However, the spin equation and zero-curvature equations constrain only $(f, g, h, \kappa, \tau)$, leaving $A, B, C$ subject only to the moving-surface compatibility equations (246)–(248).
    - *Formalization*: Refuted on an explicit moving null polynomial surface ($\kappa = 1, \tau = 0, f = 0, g = 1, h = 0, A = 1, B = 1, C = s + 1$) satisfying all Darboux, zero-curvature, and Heisenberg spin equations everywhere on $\mathbb{R}^2$ (and surface regularity wherever $s \ne -1$) with $B(s, t) = 1 \ne 0$ in `erratum_sec7_heisenberg_t_B_nonzero` (`HeisenbergSpin.lean`).

## Source & Attribution

- **Title**: *Moving null curves and integrability*
- **Author(s)**: Metin Gürses, Asli Pekcan
- **Copyright**: Copyright © 2024 Metin Gürses, Asli Pekcan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12841 (`arXiv:2401.12841v1`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: All paper declarations reside in `namespace Papers.arxiv_2401_12841`.
- **Figures**: Figures 1–3 in the source preprint (`figure1.jpg`, `figure2.jpg`, `figure3.jpg`) are 3D surface plots illustrating Examples 1 and 2 in Section 6.2. The mathematical statements illustrated by those figures—Example 1's explicit formula (451), positivity, and global smoothness (`mkdvExample1_props`), and Example 2's global positivity, global smoothness, and nonzero curvatures (`mkdvExample2_props`, `erratum_sec6_example2_no_singularities`)—are completely formalized, while the external plotting graphics themselves are non-theorem visualizations.

## Repository Structure

### Reusable Background Modules (`PaperLib/`)

- `PaperLib.Geometry.PseudoRiemannian.NullFrenet`: Anti-diagonal pseudo-Euclidean metric `antiDiagContBilin`, isometric equivalence `antiDiag3IsoLorentz` to standard 3D Minkowski space, null curves (`IsNullCurveAt`), anti-diagonal moving frames (`IsAntiDiagFrame`), `N`-dimensional null Serret–Frenet matrices (`nullFrenetMat`), zero-curvature compatibility, and the 3D null Darboux cross product `nullCross3`.
- `PaperLib.Geometry.PseudoRiemannian.BilinSurface`: Parametric surface first and second fundamental forms, regularity, unit normals, Weingarten operator, and Gauss/mean curvature identities for general symmetric continuous bilinear ambient metrics.
- `PaperLib.Analysis.PDE.HirotaBilinear`: Hirota differential operators `hirotaD1` and `hirotaD2`, linearity, Leibniz/exponential rules (`hirotaD2_exp_linear`), and mixed partial derivatives.
- `PaperLib.Analysis.PDE.HirotaSoliton`: Logarithmic KdV potential (`kdvLogPotential`) and rational MKdV potential (`mkdvRatioPotential`) with Hirota bilinear-to-PDE equivalences and one-soliton solutions.

### Paper Modules (`Papers/arxiv_2401_12841/`)

- `Papers.arxiv_2401_12841` (`Papers/arxiv_2401_12841.lean`): Umbrella module re-exporting all submodules below.
- `MovingFrames.lean`: Sections 2–3 (`N`-dimensional null Serret–Frenet equations, 3D Darboux frame `(t, n, b)`, time-evolution matrix `movingTimeMat`, zero-curvature equivalence `isZeroCurvatureAt_darboux3_iff`, and non-constant witness).
- `AknsHierarchy.lean`: Section 3 (AKNS recursion operator `R`, flows for `n = 0, 1, 2, 3`, bi-Hamiltonian operators `J₁, J₂`, Hamiltonians `H₁, H₂, H₃`, first variations `δH_m`, and variational identities).
- `AknsConservation.lean`: Section 3 (conservation laws `dH_m/dt = 0` for `m = 1, 2, 3` along decaying NLS, MKdV, and higher-order NLS flows, jointly verified on an explicit `sech`-soliton witness `exists_akns_soliton_hams_conserved`).
- `NullSurfaces.lean`: Sections 4–5 (surfaces swept by moving null curves, `IsMovingNullSurfaceAt`, integrability PDEs, first/second fundamental forms, Christoffel symbols, Weingarten operator, Gauss/mean curvatures, and NLS-system specialization).
- `KdvSurfaces.lean`: Section 6.1 (general KdV specialization `τ = τ₀`, logarithmic potential `κ = -2 ∂_s² ln F`, expanded 5th-order equation, curvature formulas, and explicit KdV one-soliton regular moving null-surface witness).
- `MkdvSurfaces.lean`: Section 6 introduction and Section 6.2 generalities (`n = 2` coupled MKdV-system, MKdV specialization `τ = k₀ κ`, curvature formulas, global smoothness criterion, and Hirota bilinear reduction at `k₀ = -8`).
- `MkdvOneSoliton.lean`: Section 6.2 one-soliton surfaces, Hirota dispersion equivalence, curvature dichotomy, Example 1, and explicit regular moving null-surface realization in `M_3` (`exists_regular_mkdv_nullSurface_witness`).
- `MkdvTwoSoliton.lean`: Section 6.2 two-soliton surfaces, Hirota verification, global denominator positivity (`p² + r² > 0`), and Example 2 analysis.
- `HeisenbergSpin.lean`: Sections 7–8 (Heisenberg spin equation `S_t = S × S_{ss}`, Darboux cross-product rules, reductions for `S ∈ {t, n, b}`, causal character of each case, and joint regular surface witnesses for all three cases).
