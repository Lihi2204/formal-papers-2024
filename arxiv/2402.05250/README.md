# Time-fractional Allen-Cahn equations versus powers of the mean curvature (`arXiv:2402.05250`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the formal asymptotic expansion showing that radial standing-wave layer
solutions of the time-fractional Allen-Cahn equation evolve to leading order by the power
$1 / \alpha$ of the mean curvature.

## Formalization Notes

### 1. Shrinking-Sphere ODE Domain (Eq. (1.5))

- **Source location**: `main.tex`, lines 148–153 (Eq. (1.5), `arXiv:2402.05250v2`, 2024-03-28):
  $$\begin{cases}
  \dot\varphi_0(t) = -\dfrac{C_\alpha}{\big(\varphi_0(t)\big)^{\frac{1}{\alpha}}} & \text{for } t \in (0, +\infty), \\
  \varphi_0(0) = 1.
  \end{cases}$$
- **Note**: For every dimension $n \ge 2$ and fractional order $\alpha \in (0, 1)$, the
  structural speed constant $C_\alpha = \big((n - 1)\gamma'(0) / c_\alpha\big)^{1/\alpha}$ is
  strictly positive, so the unique solution starting at $\varphi_0(0) = 1$ satisfies
  $$\varphi_0(t)^{(\alpha + 1)/\alpha} = 1 - \frac{\alpha + 1}{\alpha} C_\alpha t$$
  and therefore hits zero in finite extinction time
  $$T_* = \frac{\alpha}{(\alpha + 1) C_\alpha} > 0.$$
  Consequently, no positive solution exists on $(0, +\infty)$, and any continuous extension to
  $[0, T_*]$ fails to be differentiable at $t = T_*$ (the left derivative diverges to $-\infty$).
- **Formalized counterexamples** (`Papers/arxiv_2402_05250/SphereEvolution.lean`, under all
  standing assumptions $n \ge 2$, $\alpha \in (0, 1)$, $C_\alpha > 0$):
  - `Papers.arxiv_2402_05250.not_exists_global_pos_sphereRadius_solution`
  - `Papers.arxiv_2402_05250.not_exists_differentiable_at_extinctionTime_sphereRadius_solution`
  - `Papers.arxiv_2402_05250.erratum_phi0_dim2_half` (explicit witness for $n = 2$,
    $\alpha = 1 / 2$)
- **Amended formalization**: `sphereRadius` and `sphereRadius_unique_on` restrict the ODE and
  all subsequent asymptotic estimates (`timeFracKernelIntegral_*`,
  `allenCahnResidual_radialLayerAnsatz_*`) to the pre-extinction interval $t \in [0, T_*)$ (and
  $t \in (0, T_*)$ on the moving front).

### Routine Formalization Hypotheses (Not Source Discrepancies)

For precision in Lean, the following standard hypotheses that are implicit in the informal text
are stated explicitly in the formalized theorems:

- $n \ge 2$ (`hn : 2 ≤ n`, matching the $(n - 1)$-dimensional sphere in line 155 so $C_\alpha > 0$),
- $x \neq 0$ (`hx : x ≠ 0`, excluding the coordinate singularity $r = \|x\| = 0$ of the radial
  Laplacian $(n - 1) / r$), and
- $t > 0$ on the moving front $\|x\| = \varphi_0(t)$ (since $\partial_t^\alpha u(0) = 0$ gives
  $\mathcal{E}(v_\varepsilon)(x, 0) = -(n - 1) \gamma'(0) \neq 0$ at $t = 0$, $\|x\| = 1$, as
  checked in `allenCahnResidual_dim2_at_zero_front`).

## Source & Attribution

- **Title**: *Time-fractional Allen-Cahn equations versus powers of the mean curvature*
- **Authors / Creators**: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
- **Copyright**: Copyright © 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci (retained by the
  authors under the source license; no separate copyright notice is printed in `main.tex`).
- **Source**: <https://arxiv.org/abs/2402.05250> (`arXiv:2402.05250v2`, submitted 2024-02-07,
  updated 2024-03-28; `SOURCE_LICENSE.txt` lists Journal `arXiv math.AP (2024)` and an empty DOI).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint. Mathematical definitions,
  asymptotic estimates, and proofs have been translated into Lean 4 and augmented with explicit
  domain/integrability hypotheses and finite-time extinction bounds. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, identities, asymptotic kernel estimates, and
  main convergence statements in the compiled manuscript (`main.tex`,
  lines 1–293; stopping at `\end{document}` on line 549) are formalized on `EuclideanSpace ℝ (Fin n)`,
  `InnerProductSpace.Laplacian.laplacian`, and `MeasureTheory.caputoDeriv`:
  - Background literature citations in Section 1 (prior existence/uniqueness and classification
    results for mean-curvature and time-fractional flows) are prose motivation and are not
    formalized.
  - The moving-sphere ODE (Eq. (1.5)) is formalized on its maximal positivity interval
    $[0, T_*)$ rather than $(0, +\infty)$ due to finite-time extinction at
    $T_* = \alpha / ((\alpha + 1) C_\alpha)$ (see `## Formalization Notes`).
  - Residual convergence (Eq. (1.6)) is proved for all $n \ge 2$, $\alpha \in (0, 1)$,
    $t \in (0, T_*)$, and $x \in \mathbb{R}^n \setminus \{0\}$ (at $t = 0$ and $\|x\| = 1$, the
    initial residual is a nonzero constant independent of $\varepsilon$, as recorded in
    `allenCahnResidual_dim2_at_zero_front`).

## Section-to-Module Mapping

| Source section / equations | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1: Eqs. (1.2)–(1.4); Sec. 2: Eq. (2.3) | `Papers/arxiv_2402_05250/StandingWave.lean` | `allenCahnNonlin`, `standingWave`, `standingWave_ode`, `structuralConstantC`, `structuralSpeedConstant`, `IsSuperPolySmall`, `isSuperPolySmall_standingWave_deriv_scale` |
| Sec. 1: Eq. (1.5); Sec. 2: Eq. (2.4), inverse $\psi_0 = \varphi_0^{-1}$ | `Papers/arxiv_2402_05250/SphereEvolution.lean` | `extinctionTime`, `sphereRadius`, `deriv_sphereRadius_eq_ode`, `sphereRadius_unique_on`, `not_exists_global_pos_sphereRadius_solution`, `sphereRadiusInv`, `sub_sphereRadiusInv_ge_tangent`, `sub_sphereRadiusInv_sub_tangent_le` |
| Sec. 1: $\partial_t^\alpha$, Eq. (1.1), $v_\varepsilon$; Sec. 2: Eqs. (2.1)–(2.2) | `Papers/arxiv_2402_05250/FractionalPDE.lean` | `timeFracDeriv`, `timeFracDeriv_eq_gamma_mul_caputoDeriv`, `allenCahnResidual`, `radialLayer`, `radialLayerAnsatz`, `laplacian_radialLayerAnsatz`, `allenCahnResidual_radialLayerAnsatz_eq_gium`, `allenCahnResidual_radialLayerAnsatz_eq_del00a` |
| Sec. 2: Eqs. (2.5)–(2.6) (all three regimes $r < \varphi_0(t)$, $r > \varphi_0(t)$, $r = \varphi_0(t)$) | `Papers/arxiv_2402_05250/KernelAsymptotics.lean` | `timeFracKernelIntegral`, `integrableOn_timeFracKernel`, `transitionWindow`, `transitionWindow_eq_Ioo_inv`, `isSuperPolySmall_timeFracKernelIntegral_of_lt`, `isSuperPolySmall_timeFracKernelIntegral_sub_transitionWindow`, `timeFracKernelIntegral_gt_isBigO`, `timeFracKernelIntegral_eq_change_of_variables`, `timeFracKernelIntegral_eq_isBigO` |
| Sec. 1: Eq. (1.6); Sec. 2 lines 285–292 (residual convergence & 2D witness) | `Papers/arxiv_2402_05250/AsymptoticResidual.lean` | `allenCahnResidual_radialLayerAnsatz_eq_kernel`, `isSuperPolySmall_allenCahnResidual_of_lt`, `allenCahnResidual_radialLayerAnsatz_off_front_isBigO`, `allenCahnResidual_radialLayerAnsatz_on_front_isBigO`, `allenCahnResidual_radialLayerAnsatz_isBigO`, `allenCahnResidual_radialLayerAnsatz_tendsto_zero`, `allenCahnResidual_dim2_at_zero_front`, `exists_nondegenerate_allenCahn_asymptotic_witness` |
| Umbrella export | `Papers/arxiv_2402_05250.lean` | Re-exports all modules of `Papers.arxiv_2402_05250` |
