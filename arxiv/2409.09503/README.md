# Formalization of `arXiv:2409.09503v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Choon-Lin Ho's paper *"A class of exactly solvable Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry"* (`arXiv:2409.09503v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, scaling reductions, coupled Schrödinger recastings, Darboux/SUSY shape-invariance hierarchies, radial harmonic oscillator results, and Section 5.3 benchmark solutions are formalized in `Papers.arxiv_2409_09503`. Four minor typographical discrepancies in the source LaTeX (listed in `## Formalization Notes`) are amended in the positive theorems and explicitly refuted by standard-Lean-axioms counterexamples in [`Errata.lean`](Papers/arxiv_2409_09503/Errata.lean).

## Formalization Notes

The notes below record the four typographical statement discrepancies verified during the formalization of Choon-Lin Ho, *"A class of exactly solvable Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry"* (`arXiv:2409.09503v1`, `SUSY_similarCDR_arX.tex`). All four are minor, locally repairable (Case 1) slips: the paper's derivations in Sections 2, 3, 5.1, and 5.2 as well as the numerical plots in Figures 1 and 2 match the repaired expressions, and every theorem in `Papers.arxiv_2409_09503` formalizes the amended forms while [`Errata.lean`](Papers/arxiv_2409_09503/Errata.lean) supplies standard-Lean-axioms counterexamples refuting the literal text.

1. **Missing derivative on `\sigma(z)` in `C(x, t)` (`SUSY_similarCDR_arX.tex:183` and `SUSY_similarCDR_arX.tex:274`)**:
   - **Compiled text**: Section 4 (line 183) writes $C(x,t) = t^{\alpha - 1}(2 u_m(z) + \alpha z)$ and Section 5.2 Eq. (line 274) writes $C(x,t) = t^{\alpha - 1}(2 B u_{n'}^{(s')}(z) + \alpha z)$.
   - **Discrepancy and repair**: Section 3 sets $\tau(z) = 2 \sigma'(z) + \alpha z$ (`SUSY_similarCDR_arX.tex:134`), so with $\sigma(z) = u_m(z)$ or $\sigma(z) = B u_{n'}^{(s')}(z)$ the coefficient requires the derivative on the scaling diffusion function:
     $$C(x,t) = t^{\alpha - 1}\bigl(2 u_m'(z) + \alpha z\bigr), \qquad C(x,t) = t^{\alpha - 1}\bigl(2 B (u_{n'}^{(s')})'(z) + \alpha z\bigr).$$
   - **Lean verification**: Amended in `Papers.arxiv_2409_09503.cdrEigenpair_satisfiesCDROn`, `Papers.arxiv_2409_09503.ShapeInvariantSystem.cdr_satisfiesCDROn`, and `Papers.arxiv_2409_09503.radial_cdr_satisfiesCDROn`. Literal expressions without the derivative are shown not to hold as stated by `Papers.arxiv_2409_09503.erratum_sec4_literal_convection`, `Papers.arxiv_2409_09503.erratum_sec4_literal_system`, `Papers.arxiv_2409_09503.erratum_sec5_2_literal_fig1`, and `Papers.arxiv_2409_09503.erratum_sec5_2_literal_convection`.

2. **Sign slip in the time exponent of `R(x, t)` (`SUSY_similarCDR_arX.tex:184` and `SUSY_similarCDR_arX.tex:275`)**:
   - **Compiled text**: Section 4 (line 184) writes $R(x,t) = -t^{-(\alpha - 1)}(E_m - E_n) u_m(z) u_n(z)$ and Section 5.2 Eq. (line 275) writes $R(x,t) = A B t^{-(\alpha - 1)} [V_{s'}(z) - V_s(z)] u_{n'}^{(s')}(z) u_n^{(s)}(z)$.
   - **Discrepancy and repair**: Section 2 requires $\rho_{\mathrm{exp}} = \mu - 1$ (`SUSY_similarCDR_arX.tex:121`), and Section 3 sets $\mu = -\alpha$ (`SUSY_similarCDR_arX.tex:134`), giving time exponent $\mu - 1 = -(\alpha + 1)$ rather than $-(\alpha - 1)$. (In Fig. 1d, the plotted $R(x,t)$ peaks grow by roughly $11\times$ from $t = 1.0$ to $t = 0.3$, consistent with $0.3^{-2}$ at $\alpha = 1$.)
     $$R(x,t) = -t^{-(\alpha + 1)}(E_m - E_n) u_m(z) u_n(z), \qquad R(x,t) = A B t^{-(\alpha + 1)}\bigl[V_{s'}(z) - V_s(z)\bigr] u_{n'}^{(s')}(z) u_n^{(s)}(z).$$
   - **Lean verification**: Amended in `Papers.arxiv_2409_09503.cdrEigenpair_satisfiesCDROn`, `Papers.arxiv_2409_09503.ShapeInvariantSystem.cdr_satisfiesCDROn`, and `Papers.arxiv_2409_09503.radial_cdr_satisfiesCDROn`. Literal exponent $-(\alpha - 1)$ is shown not to hold as stated by `Papers.arxiv_2409_09503.erratum_sec4_literal_reaction`, `Papers.arxiv_2409_09503.erratum_sec4_literal_system`, `Papers.arxiv_2409_09503.erratum_sec5_2_literal_fig1`, and `Papers.arxiv_2409_09503.erratum_sec5_2_literal_reaction`.

3. **Missing factor `\ell` in the centrifugal term of the radial oscillator potential (`SUSY_similarCDR_arX.tex:290`)**:
   - **Compiled text**: Section 5.3 (line 290) writes $V_0(x; \mathbf{a}_0) = \frac{1}{4}\omega^2 x^2 + \frac{\ell + 1}{x^2} - \omega\bigl(\ell + \frac{3}{2}\bigr)$.
   - **Discrepancy and repair**: For the eigenstates $u_n^{(0)}(x) \propto y^{(\ell+1)/2} e^{-y/2} L_n^{\ell + 1/2}(y)$ ($y = \frac{1}{2}\omega x^2$) with spectrum $E_n^{(0)} = 2 n \omega$ and Darboux shape invariance $\ell \mapsto \ell + 1$, the centrifugal term is $\frac{\ell(\ell + 1)}{x^2}$:
     $$V_0(x; \omega, \ell) = \frac{1}{4}\omega^2 x^2 + \frac{\ell(\ell + 1)}{x^2} - \omega\left(\ell + \frac{3}{2}\right).$$
   - **Lean verification**: Amended in `Papers.arxiv_2409_09503.radialPotential` (and proved in `Papers.arxiv_2409_09503.radialWavefun_isSchrodingerSolOn` and `Papers.arxiv_2409_09503.radialPotential_darboux`). The literal expression $(\ell + 1)/x^2$ is refuted at $\omega = 1, \ell = 2$ by `Papers.arxiv_2409_09503.erratum_sec5_3_potential_schrodinger`.

4. **Exponent `-1` instead of `-1/2` in the radial oscillator normalization constant (`SUSY_similarCDR_arX.tex:300–305`)**:
   - **Compiled text**: Section 5.3 (lines 300–305) writes $N_{n\ell} = (2\omega)^{1/4} \left[\binom{n + \ell + 1/2}{n} \Gamma(\ell + 3/2)\right]^{-1}$.
   - **Discrepancy and repair**: Under $y = \frac{1}{2}\omega x^2$, $\int_0^\infty |u_n^{(0)}(x)|^2\,dx = N_{n\ell}^2 (2\omega)^{-1/2} \binom{n + \ell + 1/2}{n} \Gamma(\ell + 3/2)$, so $L^2((0,\infty))$ unit normalization requires outer exponent $-1/2$:
     $$N_{n\ell} = (2\omega)^{1/4}\left[\binom{n + \ell + \frac{1}{2}}{n}\Gamma\left(\ell + \frac{3}{2}\right)\right]^{-1/2}.$$
   - **Lean verification**: Amended in `Papers.arxiv_2409_09503.radialNormConst` and proved to give exact $L^2((0,\infty))$ orthonormality in `Papers.arxiv_2409_09503.radialWavefun_orthonormal`. The literal exponent $-1$ is shown to give $\int_0^\infty |u_0^{(0)}(x)|^2\,dx = \frac{1}{2} \neq 1$ at $\omega = 1, \ell = 3/2, n = 0$ in `Papers.arxiv_2409_09503.erratum_sec5_3_normConst_not_unit`.

## Source & Attribution

- **Title**: *A class of exactly solvable Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry*
- **Author(s)**: Choon-Lin Ho
- **Copyright**: Copyright © 2024 Choon-Lin Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09503 (`arXiv:2409.09503v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2409_09503.lean`](Papers/arxiv_2409_09503/): Umbrella export importing all five submodules.
- [`Similarity.lean`](Papers/arxiv_2409_09503/Similarity.lean): Sections 2–4 — 1D CDR PDE (`SatisfiesCDROn`), similarity variable `z = x / t^α` (`simVar`, `simField`), scaling symmetry (`similarityVar_scale`, `scalingSymmetry_exponents_iff`, `similarity_cdr_rescaled`), ODE reduction (`SatisfiesSimilarityODEOn`, `satisfiesCDROn_similarity`, `satisfiesSimilarityODEOn_of_cdr`), specialization `μ = -α`, `τ = 2σ' + α z` (`tauSpecial`, `similarityODE_special_iff`, `fokkerPlanck_self_satisfiesCDROn`), coupled Schrödinger pair recasting (`IsSchrodingerSolOn`, `IsForcedSchrodingerSolOn`, `satisfiesCDROn_of_schrodingerPair`), and Section 4 eigenpair CDR solutions (`cdrEigenpair_satisfiesCDROn`, `cdrEigenpair_swap_satisfiesCDROn`, `cdrEigenpair_reaction_eq_zero`).
- [`Supersymmetry.lean`](Papers/arxiv_2409_09503/Supersymmetry.lean): Section 5–5.2 — potential-shift ansatz `Φ = -σ ΔV` (`cdrPotentialPair_satisfiesCDROn`), Darboux transformation (`darbouxSuperpotential`, `darbouxPotential`, `darbouxState`, `darboux_factor_left_right`, `darboux_factor_right_left`, `darboux_isSchrodingerSolOn`, `darbouxState_seed_mul_eq_zero`), `ShapeInvariantSystem` (`energy_step`, `susyPotential_eq`, `susyEnergy_eq`, `susyState_isSchrodingerSolOn`, `step_iterate_add`, `energy_eq_iff_add_eq`), and Section 5.2 SUSY CDR solutions with `(n, s, A) ↔ (n', s', B)` interchange (`cdr_satisfiesCDROn`, `cdr_swap_satisfiesCDROn`, `cdr_swap_reaction_eq_neg`).
- [`RadialOscillator.lean`](Papers/arxiv_2409_09503/RadialOscillator.lean): Section 5.3 core — repaired radial harmonic oscillator potential (`radialPotential`), `L²` normalization constant (`radialNormConst`), generalized Laguerre wavefunctions (`radialWavefun`), spectrum (`radialEnergy`), `C³` regularity (`radialWavefun_contDiffOn`), Schrödinger eigenvalue verification (`radialWavefun_isSchrodingerSolOn`), `L²((0, ∞))` orthonormality (`radialWavefun_orthonormal`), Darboux shape invariance (`radialPotential_darboux`), and annihilation ladder identity (`radialWavefun_intertwine`).
- [`RadialCDR.lean`](Papers/arxiv_2409_09503/RadialCDR.lean): Section 5.3 hierarchy and benchmark — `ShapeInvariantSystem` instance (`radialShapeInvariantSystem`), `s`-step hierarchy (`radialShapeInvariantSystem_susyPotential_eq`, `radialShapeInvariantSystem_susyState_eq`, `radialShapeInvariantSystem_susyEnergy_eq`), general radial CDR theorem (`radial_cdr_satisfiesCDROn`), Fig. 1 and Fig. 2 benchmark solutions (`radial_benchmark_fig1_satisfiesCDROn`, `radial_benchmark_fig2_satisfiesCDROn`, `radial_benchmark_fig1_fig2_symm`), and joint non-vacuity witness (`radial_joint_nonvacuity`).
- [`Errata.lean`](Papers/arxiv_2409_09503/Errata.lean): Concrete standard-Lean-axioms disproofs of the literal typographical discrepancies at lines 183–184, 274–275, 290, and 300–305 of `SUSY_similarCDR_arX.tex`.

## Source Correspondence

| Paper Reference (`SUSY_similarCDR_arX.tex`, `arXiv:2409.09503v1`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Sec. 2, Eq. | `Papers.arxiv_2409_09503.SatisfiesCDROn` |
| Sec. 2, Eq. & scaling ansatz | `simVar`, `simField`, `similarityVar_scale`, `scalingSymmetry_exponents_iff`, `similarity_cdr_rescaled` |
| Sec. 2, Eq. | `SatisfiesSimilarityODEOn`, `satisfiesCDROn_similarity`, `satisfiesSimilarityODEOn_of_cdr` |
| Sec. 3, Eq. & Fokker–Planck (`ρ = 0`) | `tauSpecial`, `similarityODE_special_iff`, `similarityODE_special_div_iff`, `fokkerPlanck_self_satisfiesCDROn` |
| Sec. 3, Eq., | `similarityODE_phi_iff`, `IsSchrodingerSolOn`, `IsForcedSchrodingerSolOn`, `satisfiesCDROn_of_schrodingerPair` |
| Sec. 4, Eq. (`Φ = σ ΔE`, repaired; see `## Formalization Notes`) | `isForcedSchrodingerSolOn_constShift_iff`, `cdrEigenpair_satisfiesCDROn`, `cdrEigenpair_swap_satisfiesCDROn`, `cdrEigenpair_reaction_eq_zero` |
| Sec. 5, Eq. (`Φ = -σ ΔV`) | `isForcedSchrodingerSolOn_potentialShift_iff`, `cdrPotentialPair_satisfiesCDROn` |
| Sec. 5.1, Eq. (Darboux theorem) | `darbouxSuperpotential`, `darbouxPotential`, `darbouxState`, `darboux_eq_logDeriv`, `darboux_factor_left_right`, `darboux_factor_right_left`, `darboux_isSchrodingerSolOn`, `darbouxState_seed_mul_eq_zero` |
| Sec. 5.2, Eq. (shape invariance) | `ShapeInvariantSystem`, `energy_step`, `susyPotential_eq`, `susyEnergy_eq`, `susyState_isSchrodingerSolOn`, `step_iterate_add`, `energy_eq_iff_add_eq` |
| Sec. 5.2, Eq. & interchange (repaired; see `## Formalization Notes`) | `ShapeInvariantSystem.cdr_satisfiesCDROn`, `ShapeInvariantSystem.cdr_swap_satisfiesCDROn`, `ShapeInvariantSystem.cdr_swap_reaction_eq_neg` |
| Sec. 5.3, radial oscillator `V₀, Eₙ^(0), uₙ^(0), Nₙℓ` (repaired; see `## Formalization Notes`) | `radialPotential`, `radialNormConst`, `radialWavefun`, `radialEnergy`, `radialWavefun_contDiffOn`, `radialWavefun_isSchrodingerSolOn`, `radialWavefun_orthonormal`, `radialPotential_darboux`, `radialWavefun_intertwine` |
| Sec. 5.3, `s`-step hierarchy, Fig. 1 & Fig. 2 | `radialShapeInvariantSystem`, `radialShapeInvariantSystem_susyPotential_eq`, `radial_cdr_satisfiesCDROn`, `radial_benchmark_fig1_satisfiesCDROn`, `radial_benchmark_fig2_satisfiesCDROn`, `radial_benchmark_fig1_fig2_symm`, `radial_joint_nonvacuity` |

## Non-Vacuity & Figure Notes

- `Papers.arxiv_2409_09503.radial_joint_nonvacuity` proves simultaneously on the paper's Section 5.3 Fig. 1 parameterization (`α = ω = ℓ = 1`, `(n, s, A) = (3, 1, 1)`, `(n', s', B) = (1, 3, 3)` on `(0, ∞)`) that the domains are open, the similarity map lands in `(0, ∞)`, the CDR PDE holds, the wavefunctions have `L²((0, ∞))` unit norm, and `P(1, 1)`, `D(1, 1)`, and `R(1, 1)` are all nonzero.
- Figures 1 and 2 (`fig1a.pdf`–`fig2d.pdf`) are illustrative numerical plots of the benchmark fields; inspecting `fig1d.pdf` confirms that the plotted `R(x, t)` amplitudes scale between `t = 0.3` and `t = 1.0` as `t^{-(α+1)} = t^{-2}`, matching the amended formula rather than the typographical `t^{-(α-1)}` exponent on line 275 of `SUSY_similarCDR_arX.tex`.
