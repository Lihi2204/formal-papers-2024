# A Note about the Discrete Riesz Potential on $\mathbb{Z}^n$ (`arXiv:2407.15262v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pablo Rocha, *"A note about the discrete Riesz potential on $\mathbb{Z}^n$"* (`arXiv:2407.15262v2`, submitted 2024-07-21, revised 2026-02-24).

## Formalization Notes

Source: Pablo Rocha, *"A note about the discrete Riesz potential on $\mathbb{Z}^n$"*,
`arXiv:2407.15262v2` (submitted 2024-07-21, revised 2026-02-24), `A_note_Riesz_pot_on_Zn.tex`.

None.

## Source & Attribution

- **Title**: *A note about the discrete Riesz potential on $\mathbb{Z}^n$*
- **Author(s)**: Pablo Rocha
- **Copyright**: Copyright © 2024–2026 Pablo Rocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15262v2 (`arXiv:2407.15262v2`); arXiv math.CA (submitted 2024-07-21, revised 2026-02-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For $n \ge 1$ and $0 < \alpha < n$, the discrete Riesz potential $I_\alpha$ on $\mathbb{Z}^n$ is defined by

$$
(I_\alpha b)(j) = \sum_{i \in \mathbb{Z}^n \setminus \{j\}} \frac{b(i)}{|i - j|^{n - \alpha}}, \qquad j \in \mathbb{Z}^n.
$$

The paper proves that for $0 < p \le 1$ and $\frac{1}{q} = \frac{1}{p} - \frac{\alpha}{n}$, the operator $I_\alpha$ extends boundedly from the discrete Hardy space $H^p(\mathbb{Z}^n)$ (defined via the discrete Poisson maximal operator of Boza and Carro) into $\ell^q(\mathbb{Z}^n)$:

$$
\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le C \|b\|_{H^p(\mathbb{Z}^n)},
$$

where $C > 0$ depends only on $n$, $\alpha$, $p$, and $q$. The proof combines:

1. Strong-type $\ell^p(\mathbb{Z}^n) \to \ell^q(\mathbb{Z}^n)$ boundedness of $I_\alpha$ for $1 < p < n / \alpha$ via tensor-product domination by the one-dimensional operator $J_{\alpha / n}$ and Minkowski's integral inequality (Theorem 3.1).
2. Uniform $\ell^q(\mathbb{Z}^n)$ boundedness $\|I_\alpha a\|_{\ell^q(\mathbb{Z}^n)} \le C$ across all $(p, \infty, d_p)$-atoms $a$ ($d_p = \lfloor n(p^{-1} - 1)\rfloor$), splitting $\mathbb{Z}^n$ into the dilated cube $4\lfloor\sqrt{n}\rfloor Q_{k^0}$ (handled by Hölder's inequality and Theorem 3.1) and its complement (handled by vanishing moments up to degree $d_p$, multivariate Lagrange Taylor remainder estimates, and $\ell^{\tilde p} \to \ell^{\tilde q}$ boundedness of the discrete fractional maximal operator $M_{\alpha n / (n + N)}$).
3. The Boza–Carro atomic decomposition of $H^p(\mathbb{Z}^n)$ (Theorem 1.2) together with continuous embedding $H^p(\mathbb{Z}^n) \hookrightarrow \ell^{p_0}(\mathbb{Z}^n)$ ($1 < p_0 < n / \alpha$) and $\ell^q$ Minkowski / $q$-subadditivity estimates (Theorem 3.3).

## Scope

Every compiled definition, remark, lemma, proposition, and theorem in `A_note_Riesz_pot_on_Zn.tex` is formalized in `namespace Papers.arxiv_2407_15262` on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib.Analysis.DiscreteHardySpace.*`. Remarks 3.2 and 3.4 are bibliographic remarks citing alternative proofs and related $H^p \to H^q$ literature without additional formal claims.

## Shared Carriers (`PaperLib`)

| Mathematical Object | Shared Carrier Declaration | Module |
| --- | --- | --- |
| Euclidean lattice norm $\|k\|$ on $\mathbb{Z}^n$ (`Fin n → ℤ`) | `MeasureTheory.latticeNorm` | `PaperLib.Analysis.DiscreteHardySpace.Basic` |
| Discrete Poisson kernel $P_t^d$, maximal operator, and $H^p(\mathbb{Z}^n)$ quasinorm / membership | `MeasureTheory.discretePoissonKernel`, `MeasureTheory.discretePoissonMaximal`, `MeasureTheory.discreteHardyEQuasinorm`, `MeasureTheory.MemDiscreteHardy` | `PaperLib.Analysis.DiscreteHardySpace.Basic` |
| Discrete cubes $Q_{k^0, m}$, moment order $d_p = \lfloor n(p^{-1} - 1)\rfloor$, and $(p, \infty, d_p)$-atoms | `MeasureTheory.discreteSymmCube`, `MeasureTheory.discreteAtomOrder`, `MeasureTheory.IsDiscreteAtom` | `PaperLib.Analysis.DiscreteHardySpace.Atoms` |
| Boza–Carro atomic decomposition pillar & $H^1(\mathbb{Z}^n)$ atom/dipole inclusion | `MeasureTheory.boza_carro_discrete_hardy_atomic_decomposition`, `MeasureTheory.memDiscreteHardy_one_of_isDiscreteAtom`, `MeasureTheory.memDiscreteHardy_one_dipole` | `PaperLib.Analysis.DiscreteHardySpace.AtomicDecomposition` |
| Discrete Riesz potential $I_\alpha$, centered fractional maximal operator $M_\alpha$, and 1D kernel | `MeasureTheory.discreteRieszPotential`, `MeasureTheory.discreteRieszPotentialENorm`, `MeasureTheory.discreteFractionalMaximal`, `MeasureTheory.discreteUnitRieszKernel` | `PaperLib.Analysis.DiscreteHardySpace.RieszPotential` |
| Multivariate Fréchet Taylor polynomial | `Optimization.highOrderTaylorPoly` | `PaperLib.Optimization.HighOrder.Taylor` |

## Module & Theorem Map

All paper-specific declarations live in `namespace Papers.arxiv_2407_15262` across the modules in `Papers/arxiv_2407_15262/`:

| Paper Item (`A_note_Riesz_pot_on_Zn.tex`) | Lean Declaration(s) in `Papers.arxiv_2407_15262` | Module |
| --- | --- | --- |
| Eq. `(1)`: punctured-lattice formula for $I_\alpha b$ | `discreteRieszPotential_eq_tsum_ne` | `Preliminaries.lean` |
| Definition 1.1: $(p, \infty, d_p)$-atom characterization | `isDiscreteAtom_iff_paper` | `Preliminaries.lean` |
| Theorem 1.2: atomic decomposition of $H^p(\mathbb{Z}^n)$ | `discreteHardy_atomic_decomposition` | `MainResult.lean` |
| Section 2 multiple series Eq. `(2)` & Remark 2.1: quadratic vs. circular partial sums | `quadraticPartialSum`, `IsQuadraticallyConvergent`, `iteratedCubeSum`, `remark_bound_series`, `circularPartialSum`, `IsCircularlyConvergent`, `isQuadraticallyConvergent_norm_iff_summable`, `isCircularlyConvergent_norm_iff_summable`, `exists_quadraticallyConvergent_not_circularlyConvergent` | `Preliminaries.lean` |
| Lemma 2.2 & Eqs. `(3)`–`(5)`: convergence of $\sum_{k \ne 0} |k|^{-(n+\varepsilon)}$ | `estimate_norm_l1_le_mul_l2`, `multinomial_ineq_prod_max_le`, `quadraticPartialSum_inv_latticeNorm_le`, `summable_inv_latticeNorm_series`, `tsum_inv_latticeNorm_series_le` | `Preliminaries.lean` |
| Theorem 2.3: weak $(1,1)$ and strong $(p,p)$ bounds for $M$ ($1 < p \le \infty$) | `discreteCenteredMaximal_weak_one_one`, `discreteCenteredMaximal_lp_bound`, `discreteCenteredMaximal_lp_bound_ofReal` | `Preliminaries.lean` |
| Eq. `(6)`: Hedberg pointwise bound for $M_\alpha$ | `discreteFractionalMaximal_zero_eq_centeredMaximal`, `discreteFractionalMaximal_pointwise_le` | `Preliminaries.lean` |
| Proposition 2.4: $\ell^p(\mathbb{Z}^n) \to \ell^q(\mathbb{Z}^n)$ boundedness of $M_\alpha$ | `discreteFractionalMaximal_lp_lq` | `Preliminaries.lean` |
| Proposition 2.5: 1D operator $J_\gamma b = b + I_\gamma b$ and $\ell^p(\mathbb{Z}) \to \ell^q(\mathbb{Z})$ boundedness | `discreteUnitRieszOp`, `discreteUnitRieszOp_eq_tsum_max`, `discreteUnitRieszOp_eq_add_rieszPotential`, `discreteUnitRieszOp_lp_lq`, `discreteUnitRieszOp_single_zero_nonvacuous` | `Preliminaries.lean` |
| Theorem 3.1 & Eqs. `(7)`–`(9)`: $\ell^p(\mathbb{Z}^n) \to \ell^q(\mathbb{Z}^n)$ boundedness of $I_\alpha$ ($1 < p < n/\alpha$) | `rieszPotential_holder_pointwise_le`, `norm_rieszPotential_le_tsum_prod_unitRieszKernel`, `eLpNorm_rieszPotential_le_prod_unitRieszKernel`, `discreteRieszPotential_lp_lq` | `MainResult.lean` |
| Theorem 3.3 (also stated in Section 1): $\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le C \|b\|_{H^p(\mathbb{Z}^n)}$ | `discreteRieszPotential_hardy_lq_bound`, `memLp_discreteRieszPotential_of_memDiscreteHardy` | `MainResult.lean` |
| Eqs. `(10)`–`(12)`: atomic series pointwise, Minkowski, and $q$-subadditivity steps | `hasSum_discreteRieszPotential_of_atomic_decomp`, `enorm_discreteRieszPotential_le_tsum_atoms`, `eLpNorm_rieszPotential_le_tsum_of_one_le`, `eLpNorm_rieszPotential_rpow_le_tsum_of_lt_one`, `tsum_rpow_min_one_le_rpow` | `MainResult.lean` |
| Eq. `(13)` (uniform atom estimate) & Eqs. `(14)`–`(18)` (dilated cube split, near-field bound, Taylor remainder & far-field bounds) | `atomDilatedRadius`, `atomDilatedCube`, `tsum_norm_rieszPotential_rpow_eq_near_add_far`, `sum_nearField_rieszPotential_atom_le`, `rieszKernelTaylorPoly`, `rieszPotential_atom_eq_sum_sub_taylorPoly_of_notMem_dilated`, `abs_rieszKernel_sub_taylorPoly_le`, `norm_rieszPotential_atom_farField_le_fractionalMaximal`, `tsum_fractionalMaximal_indCube_rpow_le`, `sum_farField_rieszPotential_atom_le`, `eLpNorm_discreteRieszPotential_atom_le` | `AtomEstimate.lean` |
| Intended-domain non-vacuity & endpoint contrast ($b = \delta_0 - \delta_{e_0} \in H^1(\mathbb{Z}^n)$ vs. $\delta_0 \in \ell^1(\mathbb{Z}^n)$) | `exists_nonzero_dipole_rieszPotential_hardy_bound`, `single_pointMass_l1_not_rieszPotential_lq`, `exists_nonzero_atom_two_eLpNorm_discreteRieszPotential_le` | `MainResult.lean`, `AtomEstimate.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_15262
lake exe axioms --root Papers
```
