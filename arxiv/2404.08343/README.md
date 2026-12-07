# On the Impact of Reactive Region on the Near-Field Channel Gain (`arXiv:2404.08343v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical near-field channel gain results in Ouyang, Wang, Zhao, Zhang, and Liu, *"On the Impact of Reactive Region on the Near-Field Channel Gain"* (`arXiv:2404.08343v1`).

## Formalization Notes

The following minor notation discrepancies appear in the compiled LaTeX source `Manuscript.tex` (`arXiv:2404.08343v1`). Both are local typographical slips that do not affect the main theorems or asymptotic conclusions of the paper; compiling counterexamples and adjusted formulations under the paper's standing assumptions are formalized in `Papers/arxiv_2404_08343/ErrataCounterexamples.lean`.

1. **Sign range of direction cosines $\Phi$ and $\Theta$ in the Appendix (`Manuscript.tex:517`)**:
   - *Source statement*: To justify the translation limit (35), the Appendix states *"Since $\Phi \in [0, 1]$ and $\Theta \in [0, 1]$, we have ..."*.
   - *Discrepancy*: In Section II (`Manuscript.tex:93`), $\phi \in [0, \pi]$, $\theta \in [0, \pi]$, $\Phi = \cos\phi\sin\theta$, and $\Theta = \cos\theta$. Whenever $\phi \in (\pi/2, \pi)$ or $\theta \in (\pi/2, \pi)$ (interior points of $[0, \pi]$ with $\Psi = \sin\phi\sin\theta > 0$), $\Phi$ or $\Theta$ is strictly negative. At $\phi = \theta = 2\pi/3 \in (0, \pi)$, $\Phi = -\sqrt{3}/4 < 0$ and $\Theta = -1/2 < 0$ (`counterexample_dirCos_not_nonneg`).
   - *Adjusted formulation*: For all $\phi, \theta \in \mathbb{R}$, $\Phi \in [-1, 1]$ and $\Theta \in [-1, 1]$ (`dirCos_mem_Icc_neg_one_one`), which suffices for the shift-invariance limit (35) (`tendsto_shiftedBox_integral_div_centeredBox_integral`).

2. **Single-parameter diagonal patch in Section II.A, eq. (8) (`Manuscript.tex:164`)**:
   - *Source statement*: Equation (8) defines the $(m_x, m_z)$-th antenna element surface region as $\mathcal{S}_{m_x, m_z} = \{(m_x d + \ell, 0, m_z d + \ell) \mid \ell \in [-\sqrt{A}/2, \sqrt{A}/2]\}$.
   - *Discrepancy*: Reusing a single dummy variable $\ell$ in both the $x$- and $z$-coordinates parameterizes a one-dimensional diagonal line segment of two-dimensional area $0$ (`diagonalPatch_volume_zero`) rather than a $\sqrt{A} \times \sqrt{A}$ square patch of area $A > 0$ (as shown in `Figure 1(a)`).
   - *Adjusted formulation*: Using two independent parameters $\ell_x, \ell_z \in [-\sqrt{A}/2, \sqrt{A}/2]$, i.e., $[m_x d - \sqrt{A}/2, m_x d + \sqrt{A}/2] \times [m_z d - \sqrt{A}/2, m_z d + \sqrt{A}/2]$, gives two-dimensional area $A$ (`squarePatch_volume_eq`).

## Source & Attribution

- **Title**: *On the Impact of Reactive Region on the Near-Field Channel Gain*
- **Author(s)**: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao, Xingqi Zhang, Yuanwei Liu
- **Copyright**: Copyright © 2024 Chongjun Ouyang, Zhaolin Wang, Boqun Zhao, Xingqi Zhang, Yuanwei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08343 (`arXiv:2404.08343v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, remarks, and counterexamples are proved in `namespace Papers.arxiv_2404_08343` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Included analytical content**:
  - Three-dimensional user and array element geometry in `EuclideanSpace ℝ (Fin 3)`, direction cosines $\Phi, \Psi, \Theta$, exact Euclidean distances (eq. (6)), and full/radiating scalar dyadic Green's functions and squared moduli (eqs. (2), (11)–(13)).
  - Discrete element-wise SPD power sum identity (eqs. (9)–(13)), non-asymptotic 2D midpoint Riemann-sum approximation bound, and fixed-aperture convergence to the double integral (**Theorem 1**, eqs. (14)–(15)).
  - Appendix polar-coordinate evaluation of radial disk integrals $\hat{f}_n(R)$ (eqs. (36)–(37)), strict inscribed and circumscribed disk sandwich bounds (eq. (38), Figure 5), translation ratio limit (eqs. (34)–(35)), and asymptotic rectangular double-integral limits for $n \ge 3$ (eqs. (39)–(42)).
  - Asymptotic SPD UPA channel gains $\mathsf{G}_{\mathsf{eva}}^{\mathsf{upa}}$ and $\mathsf{G}_{\mathsf{rad}}^{\mathsf{upa}}$ (**Theorem 2**, eqs. (16)–(18)), planar-wave far-field linear divergence (eq. (20), Remark 2), reactive-to-radiating ratio $\mathsf{r}_{\mathsf{spd}}$ degradation threshold $r\Psi > \sqrt{3/20}\,(\lambda/\pi)$, evaluation $\mathsf{r}_{\mathsf{spd}} \in (0.9916, 0.9918)$ ($\approx 99.17\%$) at $r\Psi = \lambda$, and large-distance decay $\lim_{r \to \infty} \mathsf{r}_{\mathsf{spd}} = 1$ (eqs. (21)–(22), Remarks 3–4).
  - Closed-form finite-$M$ SPD ULA channel gain and large-$M$ asymptotic limits $\mathsf{G}_{\mathsf{eva}}^{\mathsf{ula}}$, $\mathsf{G}_{\mathsf{rad}}^{\mathsf{ula}}$ (**Corollary 1**, eqs. (23)–(25)), reactive gain reduction, ratio $\in (0.9834, 0.9836)$ ($\approx 98.35\%$) at $r a_\Phi = \lambda$, and large-$r$ decay (Remark 6).
  - Physical 2D CAP aperture integral and normalized coordinate reduction (**Theorem 3**, eq. (26)), SPD-to-CAP occupation-ratio scaling $\mathsf{G}_{\mathsf{p}} / \tilde{\mathsf{G}}_{\mathsf{p}} = \mu_{\mathsf{oc}}$ and coincidence at $\mu_{\mathsf{oc}} = 1$ (**Corollary 2**, eq. (27), Remark 5), asymptotic CAP channel gains $\tilde{\mathsf{G}}_{\mathsf{eva}}^{\mathsf{upa}}$ and $\tilde{\mathsf{G}}_{\mathsf{rad}}^{\mathsf{upa}}$ (**Corollary 3**, eqs. (28)–(30)), finite-aperture CAP reactive-to-radiating gain ordering (`Figure 3`), and joint satisfiability on the Section V benchmark configuration.
- **Modeling boundary**: The heuristic physical small-aperture substitutions from continuous Maxwell-Hertzian surface integrals (eqs. (1), (3)–(4), (8)–(11)) to discrete/integral channel gain formulas are modeled starting from the exact Green's function power expressions, and the numerical simulation curves plotted in Section V (`Figure 2`, `Figure 3`) are represented by their underlying analytical inequalities and parameter checks rather than plotted data arrays.

## Module Map

- `Papers/arxiv_2404_08343.lean`: Umbrella export module.
- `Papers/arxiv_2404_08343/SystemModel.lean`: Direction cosines, 3D geometry, scalar Green's functions, kernels $f_n$, boxes, discrete sums, and channel gain definitions.
- `Papers/arxiv_2404_08343/DiskIntegrals.lean`: Polar-coordinate radial integral $\hat{f}_n(R)$, strict inscribed/circumscribed disk sandwich bounds, translation identity, and asymptotic double-integral limits.
- `Papers/arxiv_2404_08343/SpdArray.lean`: Discrete SPD power sum identity, Theorem 1 Riemann-sum bound and convergence, Theorem 2 asymptotic UPA channel gains, far-field divergence, and ratio $\mathsf{r}_{\mathsf{spd}}$ bounds.
- `Papers/arxiv_2404_08343/UlaArray.lean`: Corollary 1 closed-form and asymptotic SPD ULA channel gains and wavelength/large-distance ratio bounds.
- `Papers/arxiv_2404_08343/CapArray.lean`: Theorem 3 CAP aperture integral reduction, Corollary 2 occupation-ratio scaling, Corollary 3 asymptotic CAP channel gains, and Section V finite-aperture gain ordering and benchmark verification.
- `Papers/arxiv_2404_08343/ErrataCounterexamples.lean`: Compiling counterexamples and adjusted formulations for two minor notation discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: Summary of minor notation discrepancies in `arXiv:2404.08343v1`.
