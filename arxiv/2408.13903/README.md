# arXiv:2408.13903v1 — Inverse Problem Regularization for 3D Multi-Species Tumor Growth Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, 1D variational adjoint and gradient calculus, Hessian-spectrum Tikhonov regularization, reconstruction metrics, and necrotic plateau sensitivity analysis from Ali Ghafouri and George Biros, *"Inverse Problem Regularization for 3D Multi-Species Tumor Growth Models"* (`arXiv:2408.13903v1`, 2024-08-25 source snapshot).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled TeX source of Ali Ghafouri and George Biros, *"Inverse Problem Regularization for 3D Multi-Species Tumor Growth Models"* (`arXiv:2408.13903v1`, 2024-08-25 source snapshot in the source archive). Each entry includes an explicit counterexample in Lean 4 built on the physical parameter point `ModelParams.midpoint` (`ModelParams.isPhysical_midpoint`) and smooth `2π`-periodic admissible trajectories in [Errata.lean](Papers/arxiv_2408_13903/Errata.lean), together with the amended equations proved in [LagrangianAdjointCore.lean](Papers/arxiv_2408_13903/LagrangianAdjointCore.lean), [LagrangianStateVariations.lean](Papers/arxiv_2408_13903/LagrangianStateVariations.lean), and [LagrangianAdjoint.lean](Papers/arxiv_2408_13903/LagrangianAdjoint.lean).

---

### 1. 1D `a_w` adjoint PDE (Eq. (21i), `methods.tex:255–258`)

- **Source statement (`arXiv:2408.13903v1`, Eq. (21i), `methods.tex:255–258`)**: The white-matter adjoint equation prints:
  $$-\partial_t \mathfrak{a}_w + \frac{\partial \mathcal{D} i}{\partial w} (\mathfrak{a}_w - \mathfrak{a}_i) - \delta_c (1 - o) \mathfrak{a}_o + \frac{\partial \mathcal{R} p}{\partial w}(\mathfrak{a}_w - \mathfrak{a}_p) + \frac{\partial \mathcal{R} i}{\partial w}(\mathfrak{a}_w - \mathfrak{a}_i) = 0.$$
- **Note**: Comparing directly with the first-order variation $\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0} \mathcal{L}(w + \varepsilon\,\delta w)$ of the 1D Lagrangian (Eq. (19), `methods.tex:179–192`):
  1. In the 1D oxygen equation (Eq. (16d), `methods.tex:163`), white matter enters via $-\delta_s (1 - o) w$, so the variation with respect to $w$ produces $-\delta_s (1 - o)\mathfrak{a}_o$, whereas `methods.tex:256` prints $-\delta_c (1 - o)\mathfrak{a}_o$ ($\delta_c = 10.5 \neq 4.5 = \delta_s$ at `ModelParams.midpoint`).
  2. In the diffusion coupling $(\mathfrak{a}_w - \mathfrak{a}_i)\,\mathrm{div}(\kappa\,\delta w\,\nabla i)$, integrating once by parts over the periodic box $[0, 2\pi]$ moves the divergence onto $(\mathfrak{a}_w - \mathfrak{a}_i)$, producing $-\kappa \langle \nabla(\mathfrak{a}_w - \mathfrak{a}_i), \nabla i \rangle$, whereas `methods.tex:255` retains an un-integrated operator expression $+\frac{\partial \mathcal{D}i}{\partial w}(\mathfrak{a}_w - \mathfrak{a}_i)$ (which disagrees both pointwise and after $L^2$-pairing under either reading $\mathrm{div}(\kappa \nabla i)(\mathfrak{a}_w - \mathfrak{a}_i)$ or $\mathrm{div}(\kappa (\mathfrak{a}_w - \mathfrak{a}_i)\nabla i)$).
- **Lean counterexample**: [`erratum_adjoint_aw_pde`](Papers/arxiv_2408_13903/Errata.lean#L949) exhibits a physical state `s` (`0 ≤ p, i, n, o, w ≤ 1`, `c + w ≤ 1`), smooth `2π`-periodic fields `s.i`, `a.aw`, and two admissible test variations `δwOxy(t, x) = t(1 - t)` and `δwDiff(t, x) = t(1 - t) cos(2 x₀)` where the exact Gateaux derivative of `lagrangian1D` matches the $L^2$ pairing against `trueAwResidual` while strictly disagreeing with both printed readings (`printedAwResidualMul` and `printedAwResidualOp`), including a strict sign reversal (`dDiff = κ π / 48 > 0` versus negative pairings for both printed forms) and pointwise inequality at `(1/2, 0)`.
- **Amended formalization**: [`IsAdjointSolution1D.pde_aw`](Papers/arxiv_2408_13903/LagrangianAdjointCore.lean#L239) and the variational/stationarity theorems [`hasDerivAt_lagrangian1D_w`](Papers/arxiv_2408_13903/LagrangianStateVariations.lean#L476) and [`hasDerivAt_lagrangian1D_w_eq_zero`](Papers/arxiv_2408_13903/LagrangianStateVariations.lean#L622) use `-κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ - q.δs * (1 - s.o t x) * a.ao t x`.

---

### 2. 1D `ρ`-gradient (Eq. (22b), `methods.tex:273–275`)

- **Source statement (`arXiv:2408.13903v1`, Eq. (22b), `methods.tex:273–275`)**: The partial derivative of the 1D Lagrangian with respect to proliferation rate $\rho$ prints:
  $$\frac{\partial \mathcal{L}}{\partial \rho} = \int_0^1 \int_\Omega \left( -\frac{\partial \mathcal{R}p}{\partial \rho}(\mathfrak{a}_p - \mathfrak{a}_w) - \frac{\partial \mathcal{R}i}{\partial \rho}(\mathfrak{a}_p - \mathfrak{a}_w) \right) \mathrm{d}\Omega\,\mathrm{d}t.$$
- **Note**: In `methods.tex:181–186`, $\mathcal{R} i$ enters the $\mathfrak{a}_i$ equation with coefficient $-1$ and the $\mathfrak{a}_w$ equation with coefficient $+1$, so the second term pairs $-\frac{\partial \mathcal{R}i}{\partial \rho}$ with $(\mathfrak{a}_i - \mathfrak{a}_w)$ rather than $(\mathfrak{a}_p - \mathfrak{a}_w)$.
- **Lean counterexample**: [`erratum_grad_rho`](Papers/arxiv_2408_13903/Errata.lean#L1137) evaluates the derivative of `lagrangian1D` with respect to `ρ` on `ModelParams.midpoint` with constant concentrations `p = 1/4, i = 1/4, n = 0, o = 1, w = 1/2` (`c + w = 1`) and adjoint `a_p = 0, a_i = 1, a_n = 0, a_o = 0, a_w = 0`, proving that the exact derivative is `-(π / 8) < 0` whereas `printedGradRho1D` equals `0`.
- **Amended formalization**: [`hasDerivAt_lagrangian1D_rho`](Papers/arxiv_2408_13903/LagrangianAdjoint.lean#L118) proves the exact derivative with `-reacOpDerivRho1D q ... (s.p t x) * (a.ap t x - a.aw t x) - reacOpDerivRho1D q ... (s.i t x) * (a.ai t x - a.aw t x)`.

---

### 3. 1D `o_i`-gradient (Eq. (22h), `methods.tex:286–287`)

- **Source statement (`arXiv:2408.13903v1`, Eq. (22h), `methods.tex:286–287`)**: The partial derivative with respect to the invasive oxygen threshold $o_i$ prints:
  $$\frac{\partial \mathcal{L}}{\partial o_i} = \int_0^1 \int_\Omega \frac{\partial \gamma}{\partial o_h}(1 - n)(p \mathfrak{a}_p - p \mathfrak{a}_n + i \mathfrak{a}_i - i \mathfrak{a}_n)\,\mathrm{d}\Omega\,\mathrm{d}t.$$
- **Note**: The printed right-hand side duplicates the $o_h$ necrosis derivative (which is independent of $o_i$), omitting the actual $o_i$-dependent contributions from $\alpha(o) = \alpha_0 \mathcal{H}(o_i - o)$, $\beta(o) = \beta_0 \mathcal{H}(o - o_i)$, and the reaction oxygen ramp $\mathcal{R}$ via $o_m = (o_i + o_h)/2$.
- **Lean counterexample**: [`erratum_grad_oinv`](Papers/arxiv_2408_13903/Errata.lean#L1230) uses `ModelParams.midpoint` with `p = 1/4, i = 0, n = 0, o = 0.55 ∈ (o_m, o_i), w = 1/2` and `a_p = 1, a_i = 0, a_n = 1, a_o = 0, a_w = 0`, showing `printedGradOinv1D = 0` while the true $o_i$-derivative of `lagrangian1D` is strictly positive.
- **Amended formalization**: [`hasDerivAt_lagrangian1D_oinv`](Papers/arxiv_2408_13903/LagrangianAdjoint.lean#L253) establishes the exact derivative of `lagrangian1D` with respect to `oinv` away from `(o_m, o_i)`, combining `alphaDerivOinv`, `β₀ * H'_{32}(o - o_i)`, and `reacOpDerivOinv1D` on both `p` and `i`.

---

### 4. 1D `o_h`-gradient (Eq. (22i), `methods.tex:288–289`)

- **Source statement (`arXiv:2408.13903v1`, Eq. (22i), `methods.tex:288–289`)**: The partial derivative with respect to the hypoxic oxygen threshold $o_h$ prints only the $\gamma$-transition contribution:
  $$\frac{\partial \mathcal{L}}{\partial o_h} = \int_0^1 \int_\Omega \frac{\partial \gamma}{\partial o_h}(1 - n)(p \mathfrak{a}_p - p \mathfrak{a}_n + i \mathfrak{a}_i - i \mathfrak{a}_n)\,\mathrm{d}\Omega\,\mathrm{d}t.$$
- **Note**: Because the piecewise-linear mitosis threshold $o_m = \frac{o_i + o_h}{2}$ in Eq. (2) (`methods.tex:37–42`) depends on $o_h$, on the interval $o_m < o < o_i$ the reaction operator $\mathcal{R}$ has non-vanishing derivative with respect to $o_h$, adding $-\frac{\partial(\mathcal{R}p)}{\partial o_h}(\mathfrak{a}_p - \mathfrak{a}_w) - \frac{\partial(\mathcal{R}i)}{\partial o_h}(\mathfrak{a}_i - \mathfrak{a}_w)$.
- **Lean counterexample**: [`erratum_grad_ohyp`](Papers/arxiv_2408_13903/Errata.lean#L1338) evaluates the $o_h$-derivative of `lagrangian1D` on `ModelParams.midpoint` with `p = 1/4, i = 0, n = 0, o = 0.55 ∈ (o_m, o_i), w = 1/2` and `a_p = 1, a_i = 1, a_n = 1, a_o = 0, a_w = 0`, proving `printedGradOhyp1D = 0` while the true $o_h$-derivative is strictly positive.
- **Amended formalization**: [`hasDerivAt_lagrangian1D_ohyp`](Papers/arxiv_2408_13903/LagrangianAdjoint.lean#L452) proves the complete $o_h$-derivative formula including both `reacOpDerivOhyp1D` terms on `p` and `i` away from `(o_m, o_i)`.

## Source & Attribution

- **Title**: *Inverse Problem Regularization for 3D Multi-Species Tumor Growth Models*
- **Author(s)**: Ali Ghafouri, George Biros
- **Copyright**: Copyright © 2024 Ali Ghafouri, George Biros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13903v1 (`arXiv:2408.13903v1`, submitted 2024-08-25); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source snapshot**: `main.tex` including `macros.tex`, `intro.tex`, `methods.tex`, `results.tex`, `conclusion.tex`, and compiled portions of `appendix.tex` (excluding `\iffalse ... \fi` blocks) from `arXiv:2408.13903v1` (2024-08-25).
- **Formalized mathematical content**: All biophysical model definitions, bounds, and derivatives (`Model`); `[0, 2π]^d` periodic calculus and spacetime integration by parts (`PeriodicCalculus`); 3D and 1D forward PDEs with exact transition cancellations and mass conservation (`ForwardPDE`); Picard-Lindelöf global existence of spatially homogeneous 3D and 1D classical solutions on `[0, 1]` (`ForwardWitness`); the repaired 1D adjoint PDE system, all five state Gateaux variations and stationarity theorems, exact derivatives with respect to all ten model parameters away from oxygen breakpoints `(o_m, o_i)`, and a time-varying adjoint non-vacuity witness (`LagrangianAdjointCore`, `LagrangianStateVariations`, `LagrangianAdjoint`); four statement-discrepancy counterexamples (`Errata`); the SVD-based regularization operator `U_R = U Σ⁻¹`, 3D regularized objective, strict convexity and Lax-Milgram global minimizer theory for the linearized Tikhonov surrogate with a 10D ill-posed Hessian witness (`Regularization`); and all seven evaluation measures plus hypoxic/necrotic `γ₀`-sensitivity analysis (`MetricsAndSensitivity`).
- **Empirical and numerical sections**: Sections 2.5.1–2.5.2, 3.1–3.3, and the Appendix present PETSc/AccFFT/CMA-ES numerical solver workflows, 3500-sample finite-difference Hessian histograms (Algorithm 1), synthetic noisy benchmarks, and two BraTS20 clinical MRI studies, which are empirical computational experiments rather than mathematical theorem claims.
- **Explicit standing hypotheses**:
  - Table 1 parameter bounds (`[0.001, 0.8]` for `o_h` and `[0.2, 1.0]` for `o_i`) permit `o_h ≥ o_i`; theorems requiring nondegenerate piecewise-linear oxygen intervals make the standing physical ordering `o_h < o_i` (`ModelParams.IsPhysical` or `hq : q.ohyp < q.oinv`) explicit.
  - Because `reacOxygenFactor` has kinks at `o_m = (o_i + o_h)/2` and `o_i`, exact derivatives of `lagrangian1D` with respect to state field `o` and threshold parameters `o_i`, `o_h` include the explicit away-from-breakpoints hypothesis `s.o t x ≠ q.om ∧ s.o t x ≠ q.oinv`.
  - Four mathematical statement discrepancies in `methods.tex` (Eq. (21i) and Eqs. (22b), (22h), (22i)) are formalized with counterexamples in [Errata.lean](Papers/arxiv_2408_13903/Errata.lean) and documented in `## Formalization Notes`; the adjoint PDE and gradient theorems formalize the exact amended formulas.

## Source Sections to Modules

| Source Section / Equation | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Table 1, Eqs. (2)–(13)), Section 3 (Table 2) | [Model.lean](Papers/arxiv_2408_13903/Model.lean) | `ModelParams`, `ModelParams.IsPhysical`, `ModelParams.midpoint`, `smoothHeaviside`, `alphaFn`, `betaFn`, `gammaFn`, `reacOxygenFactor`, `reacOp`, `obsC`, `obsP`, `obsN`, `obsL`, partial derivatives |
| Section 2.1 & 2.4 (Table 1, Eq. (4), Eq. (16)) | [PeriodicCalculus.lean](Papers/arxiv_2408_13903/PeriodicCalculus.lean) | `omegaBox`, `IsPeriodicBox`, `diffOp`, `integral_spatialDiv_periodic`, `integral_mul_diffOp_symm`, `integral_mul_diffOp_variation`, `intervalIntegral_mul_deriv_unit`, `integral_interval_set_swap` |
| Section 2.1 (Eq. (1)) & Section 2.4 (Eq. (16)) | [ForwardPDE.lean](Papers/arxiv_2408_13903/ForwardPDE.lean) | `ForwardState3D`, `IsForwardSolution3D`, `totalTumor_pde_3D`, `mass_conservation_3D`, `ForwardState1D`, `IsForwardSolution1D`, `mass_conservation_1D`, `totalTumor_integral_eq_1D` |
| Section 2.1 (Eq. (1)) & Section 2.4 (Eq. (16)) | [ForwardWitness.lean](Papers/arxiv_2408_13903/ForwardWitness.lean) | `exists_spatiallyConst_forwardSolution3D`, `exists_spatiallyConst_forwardSolution1D` |
| Section 2.3–2.4 (Eqs. (14)–(15), Eq. (19), Eq. (21i) `a_w` PDE, Eqs. (22b)/(22h)/(22i) `ρ`/`o_i`/`o_h` gradients) | [Errata.lean](Papers/arxiv_2408_13903/Errata.lean) | `AdjointState1D`, `objective1D`, `lagrangian1D`, `trueAwResidual`, `printedAwResidualMul`, `printedAwResidualOp`, `printedGradRho1D`, `printedGradOinv1D`, `printedGradOhyp1D`, `erratum_adjoint_aw_pde`, `erratum_grad_rho`, `erratum_grad_oinv`, `erratum_grad_ohyp`, `exists_forwardSolution1D_midpoint` |
| Section 2.3–2.4 (Eq. (14), Eq. (19), repaired Eq. (21)) | [LagrangianAdjointCore.lean](Papers/arxiv_2408_13903/LagrangianAdjointCore.lean) | `dataMisfitObj`, `lagrangian1D_eq_objective1D`, `reacOxygenFactorDerivOinv`, `reacOxygenFactorDerivOhyp`, `IsAdjointSolution1D`, `ForwardAdmissible1D`, `AdjointAdmissible1D` |
| Section 2.4 (Eq. (20) & repaired Eq. (21) stationarity) | [LagrangianStateVariations.lean](Papers/arxiv_2408_13903/LagrangianStateVariations.lean) | `hasDerivAt_lagrangian1D_{p,n,i,w,o}`, `hasDerivAt_lagrangian1D_{p,n,i,w,o}_eq_zero` |
| Section 2.4 (repaired Eq. (22)) | [LagrangianAdjoint.lean](Papers/arxiv_2408_13903/LagrangianAdjoint.lean) | `hasDerivAt_lagrangian1D_{kappa,rho,beta0,alpha0,gamma0,dc,ds,oinv,ohyp,ie}`, `midpoint_oxygen_derivs_ne_zero`, `exists_nonzero_adjointSolution1D_witness` |
| Section 2.4 Algorithm 1 & Section 2.5.3 (unlabeled 3D regularized objective, Eqs. (23)–(24)) | [Regularization.lean](Papers/arxiv_2408_13903/Regularization.lean) | `ModelParams.toVec`, `weightedEigenStack`, `leftSingularBasis`, `invSingularValue`, `illPosedRegMap`, `illPosedRegTranspose`, `regularizedObjective3D`, `linearizedSurrogateObjective`, `linearizedSurrogateMinimizer`, `existsUnique_forall_le_linearizedSurrogateObjective`, `exists_nontrivial_10D_regularized_minimizer` |
| Section 3 (Performance measures (i)–(vii), Eqs. (25)–(31), Section 3.1.1 `γ₀` sensitivity) | [MetricsAndSensitivity.lean](Papers/arxiv_2408_13903/MetricsAndSensitivity.lean) | `paramRelError`, `avgParamRelError`, `speciesRelL2Error`, `icRelL2Error`, `icRelL1Error`, `icProjectedRelL1Error`, `diceScore`, `tumorCoreDiceScore`, `necroticTransitionRate_strictMono_gamma0`, `hasDerivAt_obsN_misfit_of_stationary`, `obsN_misfit_logistic_deriv_bound`, `tendsto_obsN_misfit_logistic_deriv_zero` |

## Verification

Build the full paper target and verify axioms, module boundaries, and static checks via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_13903'
lake exe axioms --module 'Papers.arxiv_2408_13903'
```
