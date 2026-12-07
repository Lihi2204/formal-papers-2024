# A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 1: Legendre Transforms for Moments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Allan McRobie, *"A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 1: Legendre Transforms for Moments"* (`arXiv:2411.05719v1`, submitted `2024-11-08`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Recorded strictly against compiled text in `main.tex` (`arXiv:2411.05719v1`, `2024-11-08`).

### 1. Missing pressure factor `p` in Eq. (15) (Section 5)

- **Source text (Section 5, Eq. (15))**:
  The paper defines $\mathbf{P} = \frac{1}{2} p \sum_{K=1}^N \boldsymbol{\xi}^K \times \boldsymbol{\xi}^{K+1}$, and then writes
  $$\mathbf{x} \wedge \mathbf{P} = \frac{1}{2} \sum_{K=1}^N (y[\xi\eta] - z[\zeta\xi])\,\mathbf{j}\wedge\mathbf{k} + (z[\eta\zeta] - x[\xi\eta])\,\mathbf{k}\wedge\mathbf{i} + (x[\zeta\xi] - y[\eta\zeta])\,\mathbf{i}\wedge\mathbf{j},$$
  omitting the scalar pressure factor $p$ that scales $\mathbf{P}$ (note that the total-moment decomposition in Eq. (23) following Eq. (15) restores $p$). Under this 3D Euclidean identification (the Hodge dual / vector cross product $\mathbf{x} \times \mathbf{P}$ has $\mathbf{i}$-component $y P_z - z P_y$, etc., matching Eqs. (11)–(13)), the factor $p$ must also appear on the right-hand side of Eq. (15).
- **Counterexample (`Papers/arxiv_2411_05719/LoopMoments.lean`)**:
  `Papers.arxiv_2411_05719.errata_bwedgeP_missing_p_counterexample` proves that for $p = 2$, $\mathbf{x} = (0, 1, 0)$, and $\boldsymbol{\xi}^0 = (0,0,0)$, $\boldsymbol{\xi}^1 = (0,1,0)$, $\boldsymbol{\xi}^2 = (0,0,1)$, the $\mathbf{k}$-component of $\mathbf{x} \times \mathbf{P}$ equals $-1$, whereas the $p$-free $\frac{1}{2}\sum_K$ formula evaluates to $-\frac{1}{2}$.
- **Amended statement (`Papers/arxiv_2411_05719/LoopMoments.lean`)**:
  `Papers.arxiv_2411_05719.cross3_dualLoopForceVec_coord` proves the exact identity with overall factor $\frac{1}{2} p$.

### 2. Sign discrepancy in the intermediate expansion of `[\Phi\xi]` in Eq. (22) (Section 5)

- **Source text (Section 5, Eqs. (19)–(22))**:
  With $\Phi^K = x\xi^K + y\eta^K + z\zeta^K - f_K(\mathbf{x})$, Eqs. (20)–(21) expand $\Phi^{K+1}\xi^K - \Phi^K\xi^{K+1}$ (matching Eqs. (17)–(18)'s swapped-index sign $[\phi\xi] = \phi^{K+1}\xi^K - \phi^K\xi^{K+1}$ so $[\phi\xi]\,\mathbf{i}\wedge\mathbf{h} = -[\phi\xi]\,\mathbf{h}\wedge\mathbf{i}$ agrees with Eq. (16)) and Eq. (22) displays
  $$[\Phi\xi] = y[\xi\eta] + z[\zeta\xi] - f_{K+1}\xi^K + f_K\xi^{K+1},$$
  where $[\xi\eta] = \xi^K\eta^{K+1} - \xi^{K+1}\eta^K$ and $[\zeta\xi] = \zeta^K\xi^{K+1} - \zeta^{K+1}\xi^K$ (Eq. (10)). Expanding $(y\eta^{K+1} + z\zeta^{K+1} - f_{K+1})\xi^K - (y\eta^K + z\zeta^K - f_K)\xi^{K+1}$ yields $+y[\xi\eta] - z[\zeta\xi] - f_{K+1}\xi^K + f_K\xi^{K+1}$: the coefficient of $z[\zeta\xi]$ has the opposite sign. Both the total-moment decomposition Eq. (23) and the internal-moment formula Eq. (24) hold once all three components are consistently signed with $\mathbf{x} \times \mathbf{P}$.
- **Counterexample (`Papers/arxiv_2411_05719/LoopMoments.lean`)**:
  `Papers.arxiv_2411_05719.errata_line313_sign_counterexample` exhibits $\mathbf{x} = (0,0,1)$, $\boldsymbol{\xi}^0 = (1,0,0)$, $\boldsymbol{\xi}^1 = (0,0,1)$, $f_0 = f_1 = 0$, where $\Phi^1 \xi^0 - \Phi^0 \xi^1 = 1$ whereas the displayed $+ z [\zeta\xi]$ expression gives $-1$.
- **Amended statement (`Papers/arxiv_2411_05719/LoopMoments.lean`)**:
  `Papers.arxiv_2411_05719.bracket_Phi_xi_eq` proves the exact coordinate identity with `- z [ζξ]`, and `Papers.arxiv_2411_05719.dualLoopTotalMomentVec_eq_cross_add_internal` / `dualLoopTotalMomentBivector_eq_offset_add_internal` prove the complete `Total Moment = (x × P) + Internal Moment` theorem.

## Source & Attribution

- **Title**: *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 1: Legendre Transforms for Moments*
- **Author(s)**: Allan McRobie
- **Copyright**: Copyright © 2024 Allan McRobie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05719 (`arXiv:2411.05719v1`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Truthful Scope

- Every mathematical construction and identity in Sections 2–6 of `main.tex` (`arXiv:2411.05719v1`, `2024-11-08`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no imported external axiom pillars.
- The LaTeX source includes `\includegraphics` references to figure files under `Figures/*.pdf` that are not included in the accompanying arXiv LaTeX source bundle; the discrete dual loop coordinates in Section 6 (nodes `I–III` of the rectangular and curved-end frame examples) are extracted consistently from the Section 6 prose formulas ($\frac{1}{2}pts$, $\frac{1}{2}pBt^2$, $Px$, and $\frac{1}{2}pt(tB + sW\sin\psi)$).
- Surface-patch integration in Section 3 is formalized directly over finite parametric rectangles `S : ℝ × ℝ → Space3` via continuous linear transport of the Bochner interval integral on `Bivector4 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)`.

## Module & Section Mapping

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(2)): Legendre transform & Airy/Rankine stress tensors | `Papers.arxiv_2411_05719.LegendreStress` | `legendreDualAt`, `stressDualOfInv`, `hasGradientAt_stressDualOfInv`, `fenchelConjugate_gradient_eq_legendreDualAt`, `airyStress`, `airyStress_div_eq_zero`, `maxwellStress`, `maxwellStress_div_eq_zero` |
| Section 3: 4D extended space, bivectors & surface patches | `Papers.arxiv_2411_05719.LegendreStress` | `Space3`, `Space4`, `Bivector4`, `wedge4`, `forceVecOfBivector`, `totalMomentVecOfBivector`, `legendrePushforward4`, `wedge4_legendrePushforward4_eq`, `forceVecOfBivector_integral_patch`, `totalMomentVecOfBivector_integral_patch` |
| Section 3 (Eq. (3)): Discrete 4D shoelace & origin independence | `Papers.arxiv_2411_05719.LoopMoments` | `loopShoelaceBivector`, `loopShoelaceBivector_eq_neg_half_shoelace`, `loopShoelaceBivector_translate` |
| Section 4 (Eqs. (4)–(5)): Corsican sum (`a₀ = -φ`) | `Papers.arxiv_2411_05719.LoopMoments` | `corsicanLinearStress`, `corsicanBodyPoint`, `corsicanDualNode`, `corsican_a0_eq_neg_legendreDualAt` |
| Section 5 (Eqs. (6)–(26)): Internal moments & hybrid loops | `Papers.arxiv_2411_05719.LoopMoments` | `dualLoopBivector`, `dualLoopForceVec`, `dualLoopTotalMomentVec`, `dualLoopTotalMomentBivector_eq_trapezoid`, `hybridLoopMomentVec`, `dualLoopTotalMomentVec_eq_cross_add_internal`, `dualLoopTotalMomentBivector_eq_offset_add_internal`, `corsican_eq_hybrid_internalMoment` |
| Section 6 & 6.1: Rectangular and semicircular-end single-loop frames | `Papers.arxiv_2411_05719.LoopMoments` | `triPhi`, `triXi`, `triangularDualLoop_force`, `triangularDualLoop_totalMoment`, `rectFrame_hybrid_internalMoment`, `singleLoop_force_totalMoment_invariant`, `curvedArc_hybrid_internalMoment` |
- Lean modules: [Papers/arxiv_2411_05719/](Papers/arxiv_2411_05719/)
- Statement discrepancies and repairs: `## Formalization Notes`
