# Implicit-Explicit Schemes for Decoupling Multicontinuum Problems in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.16576v1` inside `namespace Papers.arxiv_2404_16576`.

## Formalization Notes

None.

All numbered theorems (Theorems 1–4) and algebraic operator / matrix identities in `paper6.tex` (`arXiv:2404.16576v1`) hold as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Hilbert-space and matrix operator conventions**: In Lean's continuous linear map partial order (`ContinuousLinearMap.partialOrder`), `0 ≤ T` on a real Hilbert space `V` characterizes self-adjoint positive semidefinite operators (`ContinuousLinearMap.nonneg_iff_isPositive`), matching the paper's convention `A = A^* ≥ 0` in Sections 3–4. For non-self-adjoint block-triangular `L`- and `U`-splittings (`Section 4`), `ImExSchemes.lean` proves both Theorem 3 under the self-adjoint Loewner hypothesis `(1 / 2) • A₂ ≤ (θ - 1 / 2) • A₁` (`two_level_imex_stability`) and the general real quadratic-form theorem (`two_level_imex_stability_of_quadForm`), together with the exact real quadratic-form identity `(θ - 1 / 2) (v ⬝ᵥ A₁ *ᵥ v) - (1 / 2) (v ⬝ᵥ A₂ *ᵥ v) = (θ / 2) (v ⬝ᵥ D *ᵥ v) + ((θ - 1) / 2) (v ⬝ᵥ A *ᵥ v)` (`imexLower_quadForm_identity`, `imexUpper_quadForm_identity`), establishing unconditional stability for `θ ≥ 1` on both fine-scale FVM and coarse-scale NLMC matrices.
- **Mixed-dimensional FVM/NLMC index families**: Fine-scale and coarse-scale discrete spaces in Sections 2 and 5 are indexed over dependent continuum cell families `ι : α → Type*` and `κ : α → Type*`, accommodating distinct cell counts across porous matrix and lower-dimensional fracture networks (`card (ι a) ≠ card (ι b)`).

## Source & Attribution

- **Title**: *Implicit-Explicit schemes for decoupling multicontinuum problems in porous media*
- **Author(s)**: Maria Vasilyeva
- **Copyright**: Copyright © 2024 Maria Vasilyeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16576 (`arXiv:2404.16576v1`, submitted 2024-04-25); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, algebraic identities, operator/matrix properties, numbered stability theorems (`Theorems 1–4`), and scheme specializations in Sections 2–4, together with the symbolic fractured-media model parameters, degree-of-freedom cardinalities, percentage relative error metrics, and concrete mixed-dimensional `2C`/`3C` instantiations in Section 5 of `arXiv:2404.16576v1`, are proved in Lean 4 under standard Lean axioms.

- **Continuous PDE & numerical-benchmark scope**: The Section 2 continuous divergence-form PDE integration-by-parts check (`pdeMulticontinuum1D_ibp`) is formalized on 1D intervals `[a, b]` alongside the general dimension-independent Hilbert direct-sum formulation (`hilbertMulticontinuumOp`). In Section 5, empirical floating-point PETSc/FEniCS simulation runs, solver iteration counts, and numerical error tables/plots (Tables 1–7, Figures 1–6) are out of scope of symbolic formalization.

Abstract operator-evolution stability theorems (`ImplicitSchemes.lean`, `ImExSchemes.lean`) are formulated on general complete real Hilbert spaces `V` (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]`) using continuous linear operators `V →L[ℝ] V`, `ContinuousLinearMap.IsStrictlyPositive`, the Loewner partial order `≤`, and `Ring.inverse M`, and connected via `matrixToCLM` to both the fine-scale finite volume method (FVM) and the coarse-scale nonlocal multicontinuum (NLMC) multiscale spatial discretizations on mixed-dimensional continuum grids `Σ a : α, ι a`.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `ProblemFormulation.lean` | Section 2 | Continuous 1D divergence-form multicontinuum PDE integration by parts and energy non-negativity under homogeneous Neumann boundary conditions (`pdeMulticontinuum1D_ibp`, `pdeMulticontinuum1D_energy_nonneg`), Hilbert direct-sum block operators (`hilbertBlockDiag`, `hilbertCouplingOp`, `hilbertMulticontinuumOp`), and `matrixToCLM` order/positivity/invertibility equivalences. |
| `FineScaleFVM.lean` | Section 2.1 | Mixed-dimensional TPFA finite volume mesh `FVMMulticontinuumMesh` and admissibility class `IsAdmissibleFVMMesh`, assembly of `fvmMass`, `fvmDiff`, `fvmCoupling`, `fvmStiffness`, and `fvmRhs`, diagonal dominance, quadratic-form identities, `PosDef` of `fvmMass`, `PosSemidef` of `fvmDiff`, `fvmCoupling`, and `fvmStiffness`, and block-diagonal dominance `0 ≤ A^{(1)} - A^{(2)}` (`fvmStiffness_blockDiag_sub_offDiag_posSemidef`). |
| `MultiscaleNLMC.lean` | Section 2.2 | Local oversampled constrained-energy-minimizing saddle-point basis problem (`nlmcBasisSystem_existsUnique`, `nlmcBasis_strict_energy_minimizer` via `Matrix.stabilizedSaddleMatrix`), Kronecker-delta coarse-cell mean reproduction (`IsNLMCBasisProjection`, `coarseCellAvg_reconstruct`), full row rank of `R` and `R_{\alpha\alpha}`, piecewise-constant coarse RHS identity (`nlmcGalerkinRhsBlock_eq_of_const_coarse`), and positivity of `nlmcCoarseMass`, `nlmcCoarseDiff`, `nlmcCoarseStiffness`, and `nlmcGalerkinMassBlock`. |
| `ImplicitSchemes.lean` | Section 3 | General `(s + 1)`-level linear multistep coupled scheme (`IsCoupledMultistepStep`), algebraic consistency order conditions, two-level `θ`-scheme solvability and unconditional energy stability (`two_level_implicit_stability`, Theorem 1) with explicit Forward Euler instability witnesses for `θ < 1 / 2`, three-level `(μ, σ)`-scheme solvability, exact energy identity, and unconditional stability (`three_level_implicit_stability`, Theorem 2), plus Vabishchevich's `(σ₁, σ₂)`-scheme, Symmetric / Leap Frog, Crank–Nicolson (`Im2-CN`), and `BDF2` (`Im2-BDF`). |
| `ImExSchemes.lean` | Section 4 | General `(s + 1)`-level linear multistep ImEx scheme (`IsImExMultistepStep`), decoupled `D`-, `L`-, and `U`-block splittings (built on `PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting`) with blockwise invertibility and exact real quadratic-form identities (`imexLower_quadForm_identity`, `imexUpper_quadForm_identity`), two-level ImEx solvability and stability (`two_level_imex_stability_of_quadForm`, `two_level_imex_stability`, Theorem 3), and three-level ImEx solvability, energy identity, and stability (`three_level_imex_stability`, Theorem 4), plus `ImEx1`, `CNLF`, `ImEx2-CNAB`, and `ImEx2-SBDF`. |
| `Benchmarks.lean` | Section 5 | Two-continuum (`2C`) and three-continuum (`3C`) fractured porous media parameter sets (`10^6` and `10^9` permeability contrasts), Peaceman well source decomposition, fine/coarse DOF cardinalities (`81474`, `161474`, `956`, `1756`), percentage `L²`, energy, and multiscale relative error metrics (`relL2ErrorPct`, `relEnergyErrorPct`, `relMultiscaleFineErrorPct`, `relMultiscaleCoarseErrorPct`) with `nlmc_reconstruct_avg_consistency`, and concrete admissible `2C`/`3C` meshes and NLMC basis projections instantiating the stability theorems. |
