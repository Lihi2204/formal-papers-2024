# Formalization of `arXiv:2407.10616v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Generalized Triply Special Relativity models and their classical limit** (`arXiv:2407.10616v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized pillars.

## Source & Attribution

- **Title**: *Generalized Triply Special Relativity models and their classical limit*
- **Author(s)**: Tea Martinić Bilać, Stjepan Meljanac, Salvatore Mignemi
- **Copyright**: Copyright © 2024 Tea Martinić Bilać, Stjepan Meljanac, Salvatore Mignemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10616 (`arXiv:2407.10616v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, algebraic identity, commutator calculation, Poisson-bracket derivation, master PDE equivalence, realization family, duality/rotation symmetry, parameter-sign obstruction, and Taylor-series calculation in Sections 1–4 of `main.tex` (`arXiv:2407.10616v1`) is formalized in `Papers/arxiv_2407_10616/`. Section 5 ("Conclusions") consists of qualitative physics outlook and open questions with no new mathematical claims.

Six statement discrepancies identified in the source preprint are documented in [Formalization Notes](#formalization-notes), each accompanied by a concrete counterexample theorem and the corresponding repaired result proved under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2407_10616.lean`](Papers/arxiv_2407_10616/): Root umbrella importing all nine leaf modules below.
- [`Minkowski.lean`](Papers/arxiv_2407_10616/Minkowski.lean): 4-dimensional Minkowski spacetime `Fin 4 → ℝ` and cotangent phase space `PhaseSpace`, metric `η = diag(-1, 1, 1, 1)`, bilinear/quadratic forms (`minkowskiBilinForm`, `minkowskiQuadraticForm`), Lorentz tensor `lorentzTensor`, and invariant phase-space coordinates `(phaseU, phaseV, phaseZ)` with `ContDiff ℝ ⊤` and `HasFDerivAt` rules.
- [`QuantumHeisenberg.lean`](Papers/arxiv_2407_10616/QuantumHeisenberg.lean): Abstract associative `ℂ`-algebra carriers for Minkowski Heisenberg (`IsMinkowskiHeisenberg`), Lorentz (`IsLorentzAlgebra`, `IsLorentzVector`), Snyder (`IsSnyderAlgebra`), and Generalized TSR algebras (`IsGeneralizedTSRRelations`, `IsPolyTSRAlgebra`), polynomial functional calculus, and shifted Snyder realizations (`snyderXShift`, `snyderX`).
- [`QuantumTSR.lean`](Papers/arxiv_2407_10616/QuantumTSR.lean): Quantum generalized TSR similarity invariance (`conjAlgEquiv`), Lorentz-generator inversion formulas `\eqref{Mmn}` and `\eqref{corpx}`, original TSR algebra identities (`tsr_original_lie_xHat_pHat`), primary (`\eqref{realp}`), dual (`\eqref{realx}`), and interpolating realizations (`interpTSRX`, `interpTSRP`), symmetric `(ε = π/4, a = 1/2)` duality (repaired dimensionless version + `α ≠ β` counterexamples), Born duality (`IsGeneralizedTSRRelations.bornDual`), and Hermitian symmetrization (`hermitianPart`).
- [`QuantumSmoothRep.lean`](Papers/arxiv_2407_10616/QuantumSmoothRep.lean): Concrete smooth momentum-space differential operator representation `WaveOp U` (`SmoothWaveFun U →ₗ[ℂ] SmoothWaveFun U`), Schrödinger Heisenberg realization (`isMinkowskiHeisenberg_schrodinger`), non-triviality (`nontrivial_waveOp_of_nonempty`), smooth polynomial Snyder/TSR realizations (`smooth_snyder_isSnyderAlgebra`, `smooth_tsr_isGeneralizedTSRRelations`), and the non-polynomial Maggiore `√(1 - u)` realization on `maggioreDomain β` (`maggiore_isSnyderAlgebra`, `maggiore_isGeneralizedTSR`, repaired commutators `maggiore_lie_*`, and missing-`i` counterexamples `maggiore_paper_lie_*_false`).
- [`SignedTSR.lean`](Papers/arxiv_2407_10616/SignedTSR.lean): Deformation parameter signs (`main.tex` lines 125–128 and 300–301): complex parameter analysis (`complex_tsr_both_neg_real`, `complex_tsr_opposite_sign_im`), signed quantum and classical TSR algebras (`IsSignedTSRRelations`, `IsSignedTSRPoissonAlgebra`), explicit realizations for `α², β² < 0` (`signed_neg_tsr_realization`, `signed_neg_tsr_poisson_realization`), and opposite-sign `σx * σp < 0` obstructions (`signed_star_tsr_opposite_sign_false`, `signed_tsrPoisson_opposite_sign_false`).
- [`PhaseSpacePoisson.lean`](Papers/arxiv_2407_10616/PhaseSpacePoisson.lean): Smooth phase-space algebra `SmoothPhaseFun Ω` equipped with `canonicalPoissonBracket Ω hΩ`, verified as a genuine `LinearMap.IsPoissonBracket` (`isPoissonBracket_canonicalPoissonBracket`), canonical and Lorentz bracket laws, `(u, v, z)` invariant chain rule (`pointwisePoisson_comp_phaseInvMap`), classical TSR Poisson algebra (`IsTSRPoissonAlgebra`), general ansatz `(ansatzX, ansatzP)`, and the seven master PDEs (`tsrPde1`–`tsrPde7`, `tsrPde5Paper`, `IsTSRPdeAt`).
- [`MasterPDEs.lean`](Papers/arxiv_2407_10616/MasterPDEs.lean): Jacobi equivalence (`tsrPoisson_jacobi_iff`, `tsrPoisson_jacobi_smoothPhaseFun_iff`) yielding `\eqref{s-j}`, ansatz bracket expansion, pointwise equivalence (`ansatz_isTSRPdeAt_iff`) using 5-tensor linear independence (`five_tensor_eq_zero_of_linearIndependent`), smooth sufficiency (`ansatz_isTSRPoissonAlgebra`), non-vacuity (`exists_linearIndependent_phaseInvMap_of_pos`, `exists_linearIndependent_phaseInvMap_of_neg`), `\eqref{e-5}` counterexample (`tsrPde5Paper_false_on_realization`), PDE `u ↔ v` / sign symmetries (`swapUV`), and `α → 0` / `β → 0` Snyder Poisson limits (`snyderPoisson_isTSRPoissonAlgebra`, `dualSnyderPoisson_isTSRPoissonAlgebra`).
- [`ClassicalRealizations.lean`](Papers/arxiv_2407_10616/ClassicalRealizations.lean): Exact classical realization families from Section 4: primary (`\eqref{1}`), dual (`\eqref{1.1}`), original TSR, Maggiore primary/dual (`maggiorePrimary_isTSRPdeAt`, `maggioreDual_isTSRPdeAt`, and `maggioreDual_fails_literal_u`), canonical phase-space rotation `phaseRot` (`\eqref{1.2}`) with symplectomorphism / Poisson-morphism solution generation (`phaseRotPullback_isTSRPoissonAlgebra`), and the smooth interpolating classical family (`classicalInterp_isTSRPoissonAlgebra`, `classicalInterp_symm_dimensionless`).
- [`ClassicalSeries.lean`](Papers/arxiv_2407_10616/ClassicalSeries.lean): Perturbative and non-standard classical solutions from Section 4: 6-parameter self-dual quadratic realization (`selfDual_satisfies_pertinent_pdes`, `selfDual_quadPoly_iff`, `selfDual_params_unique`, `selfDualGPaper_fails_pde7`), `a = b = t = r = w = 0, s = 1` specialization (`selfDual_special_case`, `meljanacCommuting_eq_ansatz`), exact `f = 1` solution `1/2 (z - √(1 - 2 v - z²))` (`exactF1G_satisfies_tsrPde1`, `exactF1G_ansatzX_poisson`), Taylor expansion `g2F1` (`exactF1G_sub_g2F1_order3`), and the second-order `f = 1` coefficient system (`f1_expansion_pde_iff`, `f1_special_solution`, `f1_paper_solution_fails_pde5_pde7`).

## Non-Vacuity

All algebraic and analytic hypothesis bundles are proved jointly satisfiable on non-degenerate intended-domain objects:
- Quantum Heisenberg/Lorentz/Snyder/TSR relations are instantiated on smooth differential operators `WaveOp U` (`isMinkowskiHeisenberg_schrodinger`, `nontrivial_waveOp_of_nonempty`, `maggiore_isGeneralizedTSR`).
- Classical Poisson realizations and the 5-tensor linear-independence hypotheses of `ansatz_isTSRPdeAt_iff` are witnessed on nonempty open domains in `PhaseSpace` (`exists_linearIndependent_phaseInvMap_of_pos`, `exists_linearIndependent_phaseInvMap_of_neg`, `zero_mem_exactF1Domain`).
- Signed parameter realizations are instantiated both in abstract Heisenberg algebras (`signed_neg_tsr_realization`) and on `SmoothPhaseFun Ω` (`signed_neg_tsr_poisson_realization`), with unconditional same-sign non-vacuity witnesses (`signed_tsrPoisson_jacobi_nonvacuous_neg`, `signed_tsrPoisson_jacobi_nonvacuous_pos`) for the Jacobi-consistent `(φ₁, φ₂) = (1, 1)` Poisson obstruction.

## Formalization Notes

This document records statement discrepancies found in `main.tex` (`arXiv:2407.10616v1`, *Generalized Triply Special Relativity models and their classical limit* by Tea Martinić Bilać, Stjepan Meljanac, and Salvatore Mignemi) during formalization. Each entry includes a concrete counterexample or refutation theorem proved under standard Lean axioms alongside the repaired theorem proved in `Papers/arxiv_2407_10616/`.

### 1. Missing Factor `i` in the Maggiore TSR Commutators (`main.tex:232`, `main.tex:238–239`)

- **Source statement (`main.tex:232`, `main.tex:238–239`, `arXiv:2407.10616v1`)**: For $\varphi_1 = \sqrt{1 - \beta^2 p^2}$, $\varphi_2 = 0$, and $h = \sqrt{1 - u}$, the printed equations write
  $$[\hat x_\mu, \hat p_\nu] = i \eta_{\mu\nu} h - \alpha\beta M_{\mu\nu}, \qquad [h, \hat x_\mu] = \beta(\alpha \hat x_\mu + \beta \hat p_\mu), \qquad [h, \hat p_\mu] = -\alpha(\alpha \hat x_\mu + \beta \hat p_\mu),$$
  omitting the imaginary factor $i$ on $-\alpha\beta M_{\mu\nu}$ and in both commutators with $h$ (compare lines 205 and 236).
- **Counterexamples (`Papers.arxiv_2407_10616`)**: On the non-trivial smooth momentum-space representation `WaveOp (maggioreDomain 1)` at $\alpha = \beta = 1$:
  - `Papers.arxiv_2407_10616.maggiore_paper_lie_xHat_pHat_false`
  - `Papers.arxiv_2407_10616.maggiore_paper_lie_h_xHat_false`
  - `Papers.arxiv_2407_10616.maggiore_paper_lie_h_pHat_false`
  (Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2407_10616.isMinkowskiHeisenberg_schrodinger` and `Papers.arxiv_2407_10616.nontrivial_waveOp_of_nonempty` on `Papers.arxiv_2407_10616.nonempty_maggioreDomain`.)
- **Repaired theorems**:
  - `Papers.arxiv_2407_10616.maggiore_lie_xHat_pHat`: proves $[\hat x_\mu, \hat p_\nu] = i(\eta_{\mu\nu} h - \alpha\beta M_{\mu\nu})$.
  - `Papers.arxiv_2407_10616.maggiore_lie_h_xHat`: proves $[h, \hat x_\mu] = i\beta(\alpha \hat x_\mu + \beta \hat p_\mu)$.
  - `Papers.arxiv_2407_10616.maggiore_lie_h_pHat`: proves $[h, \hat p_\mu] = -i\alpha(\alpha \hat x_\mu + \beta \hat p_\mu)$.

### 2. Scale Factor in the Symmetric Interpolating Realization (`main.tex:285–288`)

- **Source statement (`main.tex:285–288`, `arXiv:2407.10616v1`)**: At $\varepsilon = \pi/4$ and $a = 1/2$, the paper states the literal substitution identity
  $$\hat p_\mu = \hat x_\mu \big|_{x \leftrightarrow p}, \qquad \hat x_\mu = \hat p_\mu \big|_{x \leftrightarrow p}.$$
  Because $\alpha$ and $\beta$ enter with distinct units through $\beta/\alpha$ and $\alpha/\beta$, literal $x \leftrightarrow p$ holds only when $\alpha = \beta$ (`interpTSRX_symm_equal_params`, `interpTSRP_symm_equal_params`), whereas for general nonzero $\alpha, \beta$ the symmetry relates the rescaled dimensionless operators $\alpha \hat x_\mu$ and $\beta \hat p_\mu$ under $(x, p) \mapsto ((\beta/\alpha) p, (\alpha/\beta) x)$.
- **Counterexamples (`Papers.arxiv_2407_10616`)**:
  - `Papers.arxiv_2407_10616.interpTSR_symm_counterexample_complex`: explicit refutation in $A = \mathbb{C}$ for $\alpha = 2, \beta = 1, P_1 = 1, P_2 = 0$.
  - `Papers.arxiv_2407_10616.interpTSR_symm_false_of_sq_ne`: shows that on any non-trivial `ℂ`-algebra `A` carrying a Minkowski Heisenberg pair `(x, p)`, literal $x \leftrightarrow p$ fails for every Snyder-compatible pair $(P_1, P_2)$ whenever $\alpha^2 \neq \beta^2$.
- **Repaired theorems**:
  - Quantum: `Papers.arxiv_2407_10616.interpTSRX_symm_dimensionless` and `Papers.arxiv_2407_10616.interpTSRP_symm_dimensionless` (plus equal-parameter corollaries `interpTSRX_symm_equal_params`, `interpTSRP_symm_equal_params`).
  - Classical: `Papers.arxiv_2407_10616.classicalInterp_symm_dimensionless`.

### 3. Sign of the Leading Term in the Fifth Master PDE `\eqref{e-5}` (`main.tex:375`)

- **Source statement (`main.tex:375`, `arXiv:2407.10616v1`)**: The displayed fifth master PDE `\eqref{e-5}` (`tsrPde5Paper`) prints the first term as $-2 f \frac{\partial \tilde f}{\partial u}$, whereas extracting the $p_\mu p_\nu$ tensor component of $\{\hat x_\mu, \hat p_\nu\}$ yields $+2 f \frac{\partial \tilde f}{\partial u}$ (`tsrPde5`).
- **Counterexample (`Papers.arxiv_2407_10616`)**:
  - `Papers.arxiv_2407_10616.tsrPde5Paper_false_on_realization`: constructs an explicit smooth `IsTSRPoissonAlgebra` realization on the nonempty open domain `{w | phaseU 1 w < 1}` (`f = 1 + u`, `g = z (3 + 2 u) / (1 - u)`, `f̃ = 1 - g`, `g̃ = -f`) satisfying all seven repaired PDEs `IsTSRPdeAt` everywhere on the domain while violating `tsrPde5Paper` at `w₀ = (![0, 1, 0, 0], ![1, 1, 0, 0])`.
- **Repaired theorems**: `Papers.arxiv_2407_10616.ansatz_isTSRPdeAt_iff` and `Papers.arxiv_2407_10616.ansatz_isTSRPoissonAlgebra` establish the exact necessity and sufficiency of `tsrPde1`–`tsrPde7` using `+2 f ∂f̃/∂u` in `tsrPde5`.

### 4. Argument of $\varphi_1, \varphi_2$ in Dual and Rotated Classical Realizations (`main.tex:326`, `main.tex:366`, `main.tex:428–476`, `main.tex:526–541`)

- **Source statement (`main.tex:326`, `main.tex:366`, `main.tex:428–476`, `main.tex:526–541`, `arXiv:2407.10616v1`)**: Equations `\eqref{0.4}` and `\eqref{e-3}`–`\eqref{e-7}` write $\varphi_1(u), \varphi_2(u)$ with $u = \beta^2 p^2$, whereas the Section 4 dual realizations `\eqref{1.1}` (lines 428–476) and canonically rotated realizations (lines 526–541) evaluate $\varphi_1, \varphi_2$ on the invariant `tsrAnsatzInv` ($(\alpha \hat x + \beta \hat p)^2$, which equals $v = \alpha^2 x^2$ in the dual realization and $\beta^2 \bar p^2$ in the rotated family), rather than on $u = \beta^2 p^2$.
- **Counterexample (`Papers.arxiv_2407_10616`)**:
  - `Papers.arxiv_2407_10616.maggioreDual_fails_literal_u`: at `w = (![0, Real.sqrt 3 / 2, 0, 0], 0)` in `PhaseSpace`, `phaseInvMap 1 1 w = (0, 3 / 4, 0)`, so `tsrPde3LHS` equals $\sqrt{1 - v} = 1/2$ rather than $\sqrt{1 - u} = 1$, refuting literal `tsrPde3 ... (Real.sqrt (1 - u))`.
- **Repaired theorems**: `Papers.arxiv_2407_10616.ansatz_isTSRPoissonAlgebra_comp_tsrAnsatzInv`, `Papers.arxiv_2407_10616.dual_isTSRPdeAt`, `Papers.arxiv_2407_10616.maggioreDual_isTSRPdeAt`, `Papers.arxiv_2407_10616.rotAnsatz_isTSRPdeAt`, and `Papers.arxiv_2407_10616.classicalInterp_isTSRPoissonAlgebra` state the invariant argument cleanly.

### 5. Self-Dual Second-Order `uv` Coefficient in $g$ and $\tilde g$ (`main.tex:495`, `main.tex:503`)

- **Source statement (`main.tex:495`, `main.tex:503`, `arXiv:2407.10616v1`)**: The 6-parameter self-dual second-order expansion prints the $uv$ coefficient of $g$ (line 495) and $\tilde g$ (line 503) as $-\frac{1}{2}a + 2b + 6ab - 2r$ (`selfDualGPaper`, `selfDualGTildePaper`). Solving `\eqref{e-1}`–`\eqref{e-7}` through pertinent order (with the repaired `\eqref{e-5}`) uniquely forces $-\frac{1}{2}a + 2b + 3ab - 2r$ (`selfDualG`, `selfDualGTilde`).
- **Counterexample (`Papers.arxiv_2407_10616`)**:
  - `Papers.arxiv_2407_10616.selfDualGPaper_fails_pde7`: proves that with $+6ab$, the $\partial/\partial u$ residual of `\eqref{e-7}` at $(0, 0, 0)$ equals $6ab$, refuting `IsPertinentOrderTSR` at $a = b = 1$.
- **Repaired theorems**: `Papers.arxiv_2407_10616.selfDual_satisfies_pertinent_pdes`, `Papers.arxiv_2407_10616.selfDual_quadPoly_iff`, and `Papers.arxiv_2407_10616.selfDual_params_unique` (while `Papers.arxiv_2407_10616.selfDual_special_case` confirms that the $a = b = t = r = w = 0, s = 1$ specialization is unchanged because $ab = 0$).

### 6. Constant/Linear Terms in `\eqref{c-7}`–`\eqref{c-8}` and `f = 1` Special Solution (`main.tex:556`, `main.tex:558–564`)

- **Source statement (`main.tex:556`, `main.tex:558–564`, `arXiv:2407.10616v1`)**: Using `f = 1`, `g = -1/2 + (v + z)/2 + (v² + z²)/4 + O(3)`, and `\eqref{e-3}` ($\tilde f = 1 + g \tilde g$), expanding `\eqref{e-1}`–`\eqref{e-7}` through pertinent order (with the repaired `\eqref{e-5}`) adds $-\frac{1}{2}$ to the right-hand side of `\eqref{c-7}` and $+\frac{1}{2}$ to the right-hand side of `\eqref{c-8}`, which are omitted in line 556 (`IsF1CoeffSystemPaper`). Consequently, at $a_0 = a_1 = a_8 = 0$, the printed values $(a_5, a_6, a_9) = (1/2, 3/2, -1)$ in lines 558–564 are shifted to $(a_5, a_6, a_9) = (1, 2, -2)$, yielding $\tilde g = z + v^2 + 2 z^2 - 2 v z$ and $\tilde f = 1 - \frac{1}{2} z - \frac{1}{2} v^2 - \frac{1}{2} z^2 + \frac{3}{2} v z$.
- **Counterexample (`Papers.arxiv_2407_10616`)**:
  - `Papers.arxiv_2407_10616.f1_paper_solution_fails_pde5_pde7`: proves that the printed vector `aP = ![0, 0, 0, 1, 0, 1 / 2, 3 / 2, 0, 0, -1]` satisfies `IsF1CoeffSystemPaper`, yet yields nonzero $\partial/\partial v$ residuals $-1/4$ in `tsrPde5` and $+1/2$ in `tsrPde7` at $0$, refuting `IsPertinentOrderTSR`.
- **Repaired theorems**: `Papers.arxiv_2407_10616.f1_expansion_pde_iff` and `Papers.arxiv_2407_10616.f1_special_solution`.

### Notation Notes

- `main.tex:225`: the displayed equation includes an unmatched closing parenthesis `)` before `- \alpha\beta M_{\mu\nu})`; line 226 gives the mathematically exact reordered commutator (`Papers.arxiv_2407_10616.tsr_original_lie_xHat_pHat`).
- `main.tex:236`: the scalar operator $h$ is written $\sqrt{1 - (\alpha \hat x_\mu + \beta \hat p_\mu)^2}$ with an index $\mu$, denoting the Minkowski contraction `tsrInvOp α β x̂ p̂` $= \beta^2 p^2$ formalized in `Papers.arxiv_2407_10616.maggioreH`.
