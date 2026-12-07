# Optimal Transportation by Orthogonal Coupling Dynamics (`arXiv:2410.08060`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Mohsen Sadr, Peyman Mohajerin Esfahani, and
Hossein Gorji, *Optimal Transportation by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`,
SIAM Journal on Scientific Computing, DOI `10.1137/25m1734555`).

All definitions, lemmas, propositions, theorems, remarks, non-vacuity witnesses, and formalization notes
counterexamples are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Two minor typos in the compiled LaTeX source (the drift sign in Equation
`eq:vlasov` / Theorem 2.4 and the rightmost exponent of $J_{\mathrm{OT}}$ in Proposition 4.1
and Theorem 4.3) are documented in [Formalization Notes](#formalization-notes) with counterexamples to the literal
printed forms and full proofs of the amended statements.

Sections 5–6 and the Appendix of the paper describe the numerical particle/RK4 Monte-Carlo
algorithm and empirical experiments (density estimation, color interpolation, and benchmarking
against Neural Optimal Transport), which contain no additional mathematical theorems.

## Formalization Notes

This document records two minor mathematical typos found in the compiled LaTeX source
`main_arxiv.tex` of Mohsen Sadr, Peyman Mohajerin Esfahani, and
Hossein Gorji, *Optimal Transportation by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`,
SIAM Journal on Scientific Computing, DOI `10.1137/25m1734555`). Both issues are locally
repairable; for each, the formalization provides a counterexample to the literal printed
statement under all standing assumptions, together with the amended theorem and all downstream
results, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Drift Sign in the Weak-Form Vlasov Equation (`eq:vlasov`, Theorem 2.4)

- **Source location**: `main_arxiv.tex:383` (Equation `eq:vlasov`), `main_arxiv.tex:391–396`
  (Theorem 2.4 / `theorem:vlasov`), and `main_arxiv.tex:946–957` (proof of Theorem 2.4) in
  `arXiv:2410.08060`.
- **Literal statement**: Equation `eq:vlasov` prints
  $$\partial_t \rho_t + \nabla_x \cdot \bigl(\rho_t \mathsf{S}_{p_t,x}[\nabla_x c]\bigr) + \nabla_y \cdot \bigl(\rho_t \mathsf{S}_{p_t,y}[\nabla_y c]\bigr) = 0,$$
  and the proof on lines 946–957 writes $v_{1,t} = \mathsf{S}_{p_t,x}[\nabla_x c]$ and
  $v_{2,t} = \mathsf{S}_{p_t,y}[\nabla_y c]$.
- **Note**: In Equation `eq:main-ODE` (`main_arxiv.tex:236–238`), the OCD velocity field is
  defined with a minus sign:
  $$v_{1,t}^{\mathrm{ocd}} = -\nabla_x c + \mathbb{E}_{p_t}[\nabla_x c \mid X_t] = -\mathsf{S}_{p_t,x}[\nabla_x c], \qquad v_{2,t}^{\mathrm{ocd}} = -\mathsf{S}_{p_t,y}[\nabla_y c].$$
  Because the continuity equation for $\dot{Z}_t = v_t(Z_t)$ is
  $\partial_t \rho_t + \nabla \cdot (\rho_t v_t) = 0$, substituting
  $v_t = -(\mathsf{S}_{p_t,x}[\nabla_x c], \mathsf{S}_{p_t,y}[\nabla_y c])$ produces minus signs
  on both divergence terms:
  $$\partial_t \rho_t - \nabla_x \cdot \bigl(\rho_t \mathsf{S}_{p_t,x}[\nabla_x c]\bigr) - \nabla_y \cdot \bigl(\rho_t \mathsf{S}_{p_t,y}[\nabla_y c]\bigr) = 0.$$
  Equivalently, in weak form against $g \in C_c^\infty(\mathbb{R}^{2n})$,
  $$\frac{d}{dt}\int g\,\rho_t\,dx\,dy = -\int \bigl(\nabla_x g \cdot \mathsf{S}_{p_t,x}[\nabla_x c] + \nabla_y g \cdot \mathsf{S}_{p_t,y}[\nabla_y c]\bigr)\,\rho_t\,dx\,dy.$$
- **Counterexample**: Along the explicit 1D standard Gaussian $L^2$-OCD flow between
  $\mathcal{N}(0, 1)$ and $\mathcal{N}(0, 1)$ (`Papers.arxiv_2410_08060.stdGauss_IsL2OCDSolution`,
  which satisfies all standing regularity and coupling assumptions), there exists a smooth
  compactly supported test function $g \in C_c^\infty(\mathbb{R} \times \mathbb{R})$ at $t = 1$
  for which the literal positive-sign weak-form identity fails; proved in
  `Papers.arxiv_2410_08060.vlasov_literal_sign_false`.
- **Formalization**: Formalized with the corrected minus signs in
  `Papers.arxiv_2410_08060.theorem_vlasov_weak` (weak density form) and
  `Papers.arxiv_2410_08060.theorem_vlasov_continuityEquation` (via
  `TauCeti.IsContinuityEquation`).

### 2. Rightmost Exponent in the Gaussian Optimal Transport Cross-Correlation (Proposition 4.1 & Theorem 4.3)

- **Source location**: `main_arxiv.tex:1298–1301` and `main_arxiv.tex:1328–1331` (Proposition 4.1 /
  `prop:OCD-Gaussian`), and `main_arxiv.tex:1353` (Theorem 4.3 / `thm:expon-gauss`) in
  `arXiv:2410.08060`.
- **Literal statement**: Both Proposition 4.1 and Theorem 4.3 print the Gaussian optimal transport
  cross-correlation matrix as
  $$J_{\mathrm{OT}}^{\text{lit}} = \Sigma_\mu^{1/2}\bigl(\Sigma_\mu^{1/2}\Sigma_\nu\Sigma_\mu^{1/2}\bigr)^{1/2}\Sigma_\mu^{1/2}.$$
- **Note**: For centered Gaussian measures $\mu = \mathcal{N}(0, \Sigma_\mu)$ and
  $\nu = \mathcal{N}(0, \Sigma_\nu)$ with $\Sigma_\mu, \Sigma_\nu \succ 0$, the Brenier optimal
  transport map is
  $T(x) = \Sigma_\mu^{-1/2}\bigl(\Sigma_\mu^{1/2}\Sigma_\nu\Sigma_\mu^{1/2}\bigr)^{1/2}\Sigma_\mu^{-1/2} x$,
  so the cross-correlation matrix $\mathbb{E}[X T(X)^\top] = \Sigma_\mu T^\top$ is
  $$J_{\mathrm{OT}} = \Sigma_\mu^{1/2}\bigl(\Sigma_\mu^{1/2}\Sigma_\nu\Sigma_\mu^{1/2}\bigr)^{1/2}\Sigma_\mu^{-1/2},$$
  with $\Sigma_\mu^{-1/2}$ rather than $\Sigma_\mu^{1/2}$ as the rightmost factor. In particular,
  when $[\Sigma_\mu, \Sigma_\nu] = 0$, the corrected formula evaluates to
  $(\Sigma_\mu \Sigma_\nu)^{1/2} = Q\,\mathrm{diag}(\sqrt{\sigma_{\mu,i}\sigma_{\nu,i}})\,Q^\top$,
  matching the equilibrium $J_\infty$ computed in the paper's own proofs of Proposition 4.1 and
  Theorem 4.3, whereas the printed formula evaluates to
  $\Sigma_\mu^{3/2}\Sigma_\nu^{1/2} = Q\,\mathrm{diag}(\sigma_{\mu,i}^{3/2}\sigma_{\nu,i}^{1/2})\,Q^\top$.
- **Counterexample**: For $n = 1$ with commuting positive definite covariances
  $\Sigma_\mu = 4 I_1$ and $\Sigma_\nu = I_1$, the literal formula evaluates to $8 I_1$ whereas
  the true Gaussian optimal transport cross-correlation (and Riccati equilibrium) is $2 I_1 \ne 8 I_1$;
  proved in `Papers.arxiv_2410_08060.gaussian_JOT_literal_formula_false`.
- **Formalization**: Defined in `Papers.arxiv_2410_08060.gaussianJOT`, verified against the Gaussian
  Brenier map for general positive definite covariances in
  `Papers.arxiv_2410_08060.brenierMap_posDef_pushforward_and_crossCorr`, and used throughout
  Proposition 4.1 (`Papers.arxiv_2410_08060.prop_ocd_gaussian`,
  `Papers.arxiv_2410_08060.prop_ocd_gaussian_process`) and Theorem 4.3
  (`Papers.arxiv_2410_08060.thm_expon_gauss_explicit`,
  `Papers.arxiv_2410_08060.thm_expon_gauss`,
  `Papers.arxiv_2410_08060.thm_expon_gauss_process`).

## Source & Attribution

- **Title**: *Optimal Transportation by Orthogonal Coupling Dynamics*
- **Author(s)**: Mohsen Sadr, Peyman Mohajerin Esfahani, Hossein Gorji
- **Copyright**: Copyright © 2024 Mohsen Sadr, Peyman Mohajerin Esfahani, Hossein Gorji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08060 (`arXiv:2410.08060v2`); DOI: https://doi.org/10.1137/25m1734555; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2410_08060.lean`: umbrella module re-exporting all submodules.
- `Papers/arxiv_2410_08060/Defs.lean`: Euclidean carrier `E n`, coordinate σ-algebras `mFst`/`mSnd`,
  conditional expectation operators `projX`/`projY`/`orthX`/`orthY` and their `L²` bounded linear
  forms, tangent space `tanSpace2`, partial gradients `gradX`/`gradY`, `l2Cost`, `costFunctional`,
  `crossCorr`, Assumption 3.1 (`ODERegularity`), `IsGenODESolution`, `IsOCDSolution`,
  `IsL2OCDSolution`, and `gaussianJOT`/`gaussianJOTLiteral`.
- `Papers/arxiv_2410_08060/CondExp.lean`: Section 3.1 `L²` conditional expectation contraction and
  self-adjointness, stability of `orthXL2`/`orthYL2`, closedness of `tanSpace2`, Lemma 3.4,
  Lemma 3.5, Remark 2.8 (general `C¹` cost steepest descent), and `L²`-cost gradient identities.
- `Papers/arxiv_2410_08060/MeasureTest.lean`: measure extensionality against $C_c^\infty$ test
  functions, differentiation under expectation for `ODERegularity` trajectories, and regularity of
  the explicit standard Gaussian `L²`-OCD flow.
- `Papers/arxiv_2410_08060/StructuralProps.lean`: Propositions 2.1, 2.2, 2.3, 2.5 and Theorems 2.4
  and 2.6.
- `Papers/arxiv_2410_08060/MatrixDiag.lean`: simultaneous orthogonal diagonalization of commuting
  symmetric matrices, eigenbasis formulas for `CFC.sqrt` and `gaussianJOT`, spectral-norm bounds,
  Gaussian Brenier map verification, and Note 2 counterexample.
- `Papers/arxiv_2410_08060/GaussianCondExp.lean`: jointly centered Gaussian laws, moments, and
  conditional expectations `E[Y | X] = Jᵀ Σ_μ⁻¹ X` and `E[X | Y] = J Σ_ν⁻¹ Y`.
- `Papers/arxiv_2410_08060/GaussianWitness.lean`: non-vacuity of `IsL2OCDSolution` on the explicit
  standard Gaussian flow and Note 1 counterexample to the literal positive Vlasov drift sign.
- `Papers/arxiv_2410_08060/GaussianOCD.lean`: derivation and Grönwall uniqueness of the Gaussian
  matrix Riccati ODE (`eq:riccati`), Proposition 4.1, and Theorem 4.3.

## Paper-to-Lean Correspondence

| Paper Reference (`main_arxiv.tex`) | Lean Declaration (`Papers.arxiv_2410_08060.*`) |
|---|---|
| Assumption 3.1 (`ass:regularity`, L674) | `ODERegularity`, `stdGauss_IsL2OCDSolution` (non-vacuity) |
| Section 3.1 (`prop:cont`, `prop:self`, L656) | `condExp_l2_contraction`, `condExp_self_adjoint` |
| Remark on stability of `S_p` (L703) | `norm_orthXL2_le`, `opNorm_orthXL2_le_one`, `orthX_lipschitz_of_condExp_lipschitz`, `orthY_lipschitz_of_condExp_lipschitz` |
| Remark on `Tan_{p_t,2} Π(μ, ν)` (`remark:kernel_space`, L727) | `isClosed_kerProjX`, `isClosed_kerProjY`, `isClosed_tanSpace2` |
| Proposition 2.1 (`prop:marg-pres`, L335) | `prop_marg_pres`, `ocd_marg_pres` |
| Proposition 2.2 (`prop:pos`, L347) | `prop_pos_deriv`, `prop_pos`, `prop_pos_antitone`, `prop_pos_deriv_eq_zero_iff` |
| Proposition 2.3 (`prop:sub-opt`, L364) | `perturbedCoupling`, `isCoupling_perturbedCoupling`, `costFunctional_perturbedCoupling_lt`, `prop_sub_opt` |
| Theorem 2.4 (`theorem:vlasov`, L391; repaired, see `## Formalization Notes`) | `theorem_vlasov_weak`, `theorem_vlasov_continuityEquation`, `vlasov_literal_sign_false` |
| Lemma 3.4 (`lemma:pos-def`, L1028) | `lemma_pos_def`, `lemma_pos_def_of_rv` |
| Proposition 2.5 (`prop:spd`, L542) | `crossCorr_zero_of_prod`, `prop_spd_deriv`, `prop_spd` |
| Lemma 3.5 (`lemma:opt-marg-pres`, L1116) | `lemma_opt_marg_pres_X`, `lemma_opt_marg_pres_Y` |
| Theorem 2.6 (`theorem:sharp-descent`, L553) | `theorem_sharp_descent_deriv`, `sharpDescentObj_eq_half_sub`, `theorem_sharp_descent` |
| Remark 2.8 (`rem:gen-cost`, L612) | `remark_gen_cost_steepest_descent` |
| Gaussian Riccati ODE (`eq:riccati`, L1271) | `gaussian_condExp_Y_given_X`, `gaussian_condExp_X_given_Y`, `gaussian_l2ocd_riccati`, `isRiccatiSolution_riccatiExplicit`, `eq_of_isRiccatiSolution` |
| Proposition 4.1 (`prop:OCD-Gaussian`, L1281; repaired, see `## Formalization Notes`) | `brenierMap_posDef_pushforward_and_crossCorr`, `prop_ocd_gaussian`, `prop_ocd_gaussian_process`, `gaussian_JOT_literal_formula_false` |
| Theorem 4.3 (`thm:expon-gauss`, L1346; repaired, see `## Formalization Notes`) | `thm_expon_gauss_explicit`, `thm_expon_gauss`, `thm_expon_gauss_process` |
