# Optimal Prediction of Multivalued Functions from Point Samples

Lean 4 formalization of Simon Foucart, *"Optimal Prediction of Multivalued Functions from Point Samples"*, `arXiv:2412.09894v1` (`math.OC`, 2024).

## Formalization Notes

During the formalization of Simon Foucart, *"Optimal Prediction of Multivalued Functions from Point Samples"*, `arXiv:2412.09894v1`, implicit regularity and constraint-qualification hypotheses were identified and verified with explicit counterexamples under standard Lean axioms, together with two minor typeclass/symmetry clarifications.

### 1. Slater / Interior-Point Qualification in Convex Intersection Duality (Theorem 7 / `ThmMainDuality`, Lemma 5 / `Lem1`, Lemma 6 / `Lem2`)

- **Source location**: `arXiv:2412.09894v1`, Section 3.1 (Lemma 5, Lemma 6, Theorem 7).
- **Note**: Theorem 7 (`ThmMainDuality`) states strong convex intersection duality
  $$\sup_{f \in \bigcap_{k=1}^K \mathcal{C}_k} \eta(f) = \min_{\substack{\mu_1,\ldots,\mu_K \in F^* \\ \sum_{k=1}^K \mu_k = \eta}} \sum_{k=1}^K \sup_{f_k \in \mathcal{C}_k} \mu_k(f_k)$$
  for arbitrary convex subsets $\mathcal{C}_1, \ldots, \mathcal{C}_K$ of a real vector space $F$ without a constraint qualification. In its proof, the Minkowski gauge $\rho_{\mathcal{C}_k - \overline{f}}$ can take $+\infty$ unless $\mathcal{C}_k - \overline{f}$ is absorbent, so dominated extension requires nonemptiness of $\bigcap_{k=1}^K \mathcal{C}_k$ together with absorbency of $K - 1$ of the shifted sets $\mathcal{C}_k - \overline{f}$ (or $\overline{f} \in \mathrm{int}(\mathcal{C}_k)$ for $k \ne k_0$ in topological dual spaces). Its consequences Lemma 5 (`Lem1`, linear equality constraint $f \in \mathcal{C},\, \mathcal{A}(f) = b$) and Lemma 6 (`Lem2`, convex cone intersection $f \in \mathcal{K} \cap \mathcal{C}$) likewise omit a constraint qualification.
- **Counterexample (`ConvexDuality.lean`)**: In $F = \mathbb{R}^3$, let $\mathcal{C}_0 = \{(x, y, z) \in \mathbb{R}^3 : y = 0\}$, let $\mathcal{C}_1 = \{(x, y, z) \in \mathbb{R}^3 : y \ge 0,\, z \ge 0,\, x^2 \le 2 y z\}$ be the rotated Lorentz cone, and let $\eta(x, y, z) = x$. Both sets are closed and convex with $0 \in \mathcal{C}_0 \cap \mathcal{C}_1 = \{(0, 0, z) : z \ge 0\}$, so the primal supremum equals $0$; however, for every decomposition $\mu_0 + \mu_1 = \eta$ in $(\mathbb{R}^3)^*$, the dual sum $\sup_{\mathcal{C}_0} \mu_0 + \sup_{\mathcal{C}_1} \mu_1$ equals $+\infty$ (`thmMainDuality_lorentz_counterexample`, `lem1_lorentz_counterexample`, `lem2_lorentz_counterexample`).
- **Resolution in formalization**: `thmMainDuality_algebraic`, `thmMainDuality_topological`, `lem1_algebraic`, `lem1_matrix_algebraic`, `lem1_matrix_topological`, `lem2_algebraic`, and `lem2_topological` incorporate the standard Slater absorbency/interior qualification, and `DependentRecovery.lean`, `HilbertRecovery.lean`, and `ContinuousRecovery.lean` carry that qualification explicitly into `thmAbs_algebraic`, `thmAbs_topological`, `thmAbs4AppSet`, `thmIntersection`, `corResHil`, `corCNonneg`, `thmIntroHilb`, and `thmIntroCont`.

### 2. Codomain Completeness in Proposition 13 (`PropApp`) (i-a), (ii), (iii)

- **Source location**: `arXiv:2412.09894v1`, Appendix, Proposition 13 (`PropApp`).
- **Note**: Proposition 13 (`PropApp`) states near-optimality of affine (or linear) recovery maps for a linear quantity of interest $\Gamma : F \to Z$ taking values in a normed space $Z$. The proof invokes the equality between the absolute projection constant $\mathrm{proj}(Z)$ and the linear extension constant (citing P. Wojtaszczyk, *Banach Spaces for Analysts*, Theorem 5), which requires $Z$ to be a Banach space (complete) or finite-dimensional (such as $Z = \ell_p^N(\mathbb{R})$ in the main body of the paper).
- **Counterexample (`OptimalRecoveryCounterexamples.lean`)**: Taking $Z \subset \ell_1(\mathbb{N})$ to be the incomplete normed subspace of finitely supported sequences, $M = 1$ scalar observation, and a suitable origin-symmetric convex model set $\mathcal{K} \subseteq F$, `propAppFactor Z 1 ≤ 2` and a nonlinear recovery map achieves worst-case error at most $2$, whereas every affine recovery map $\Delta : \mathbb{R}^1 \to^{\mathrm{a}} Z$ has infinite worst-case error `gwce K Λ Γ Δ = ⊤` (`propApp_incomplete_counterexample`).
- **Resolution in formalization**: `OptimalRecoveryNearOptimal.lean` proves Proposition 13 (i-a), (ii), and (iii) under `[CompleteSpace Z]` (`propApp_complete_affine`, `propApp_complete_linear_of_zero_mem`, `propApp_complete_symmetric`) and under `[FiniteDimensional ℝ Z]` (`propApp_finiteDimensional_affine`, `propApp_finiteDimensional_linear_of_zero_mem`, `propApp_finiteDimensional_symmetric`).

### 3. `+ ε` Slack in the Garling–Gordon Codimension-$M$ Projection Bound

- **Source location**: `arXiv:2412.09894v1`, Appendix, proof of Proposition 13 (`PropApp`).
- **Note**: In the proof of Proposition 13 (`PropApp`), the text selects a projection $P$ from $G''$ onto the codimension-$M$ subspace $\ker(\Lambda)$ with operator norm at most $1 + \sqrt{M}$ (citing P. Wojtaszczyk, *Banach Spaces for Analysts*, Corollary 11). In general Banach spaces, the infimum of $\|P\|$ over continuous linear projections onto a codimension-$M$ subspace is bounded above by $1 + \sqrt{M}$, so for every $\varepsilon > 0$ there exists a projection with $\|P\| \le 1 + \sqrt{M} + \varepsilon$, whereas the exact bound $1 + \sqrt{M}$ need not be attained.
- **Counterexample (`OptimalRecoveryCounterexamples.lean`)**: In $C([0, 1], \mathbb{R})$ with $M = 1$ and $\lambda_0(f) = \int_0^{1/2} f(x)\,dx - \int_{1/2}^1 f(x)\,dx$, the kernel $\ker(\lambda_0)$ is a closed hyperplane of codimension $1$ (`finrank_quotient_ker_signedHalfIntegralCLM`), yet every continuous linear projection $P : C([0, 1], \mathbb{R}) \to \ker(\lambda_0)$ satisfies $\|P\| > 2 = 1 + \sqrt{1}$ (`forall_projection_ker_norm_gt_two`).
- **Resolution in formalization**: `OptimalRecoveryCore.lean` and `OptimalRecoveryNearOptimal.lean` select projections/extensions within arbitrary $\varepsilon > 0$ of the infimal constant (`exists_extension_of_projectionConstant_lt`) and pass to the limit $\varepsilon \downarrow 0$ in `propApp_complete_affine` and `propApp_finiteDimensional_affine`, preserving the final near-optimality factor $2 \min\{\mathrm{proj}(Z), 1 + \sqrt{M}\}$.

### 4. Compact Metric Space Assumption in Theorem 2 (`ThmIntroCont`) and Corollary 12 (`CorCNonneg`)

- **Source location**: `arXiv:2412.09894v1`, Section 1 (Theorem 2 / `ThmIntroCont`) and Section 4.2 (Corollary 12 / `CorCNonneg`).
- **Note**: The source paper states Theorem 2 and Corollary 12 for $C(\mathcal{X})$ on a compact set $\mathcal{X}$. The formalization assumes `[MetricSpace X]` (in addition to `[CompactSpace X]`, `[MeasurableSpace X]`, `[BorelSpace X]`) so that `PaperLib`'s signed Riesz–Markov–Kakutani equivalence `MeasureTheory.signedRieszMarkovEquiv` applies to identify `StrongDual ℝ C(X, ℝ)` with `RadonSignedMeasure X`.

### 5. Origin-Symmetry Clarification in Scalar Linear Optimal Recovery (`propApp_scalar_linear`)

- **Source location**: `arXiv:2412.09894v1`, Section 1 (item (i)) and Appendix, Proposition 13 (ii) (`PropApp`).
- **Note**: Proposition 13 (ii) states that if $\mathcal{K}$ is convex and contains the origin, then affine can be replaced by linear. For the near-optimality factor $2C$ in Proposition 13 (i-a), choosing $\overline{f} = 0 \in \mathcal{K}$ turns $\Delta^{\mathrm{aff}}$ into a linear map (`propApp_complete_linear_of_zero_mem`, `propApp_finiteDimensional_linear_of_zero_mem`). For exact scalar optimality in Proposition 13 (i-b), however, $0 \in \mathcal{K}$ alone does not force the midpoint offset $d = (I + S)/2$ to vanish unless $\mathcal{K}$ is symmetric about the origin (matching Section 1, item (i), of the paper). Accordingly, `propApp_scalar_linear` assumes origin-symmetry (`∀ f ∈ K, -f ∈ K`) rather than only `0 ∈ K`.

## Source & Attribution

- **Title**: *Optimal Prediction of Multivalued Functions from Point Samples*
- **Author(s)**: Simon Foucart
- **Copyright**: Copyright © 2024 Simon Foucart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09894 (`arXiv:2412.09894v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, and corollary in `main.tex` (`arXiv:2412.09894v1`) is formalized inside `namespace Papers.arxiv_2412_09894` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Canonical shared carriers from `Mathlib` and `PaperLib` are used throughout, including `PiLp`, `Submodule`, `StrongDual`, `Module.Dual`, `ContinuousLinearEquiv`, `InnerProductSpace.toDual`, `ContinuousLinearMap.adjoint`, `RKHS`, `C(X, ℝ)`, `MeasureTheory.RadonSignedMeasure`, and `MeasureTheory.signedRieszMarkovEquiv`.
- Three implicit regularity / constraint-qualification conditions identified during formalization (Slater interiority/absorbency in convex intersection duality, codomain completeness in general Banach near-optimality, and the $+ \varepsilon$ slack in the Garling–Gordon codimension-$M$ projection bound) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`OptimalRecoveryCore.lean`](Papers/arxiv_2412_09894/OptimalRecoveryCore.lean) | Overview & Appendix (`PropApp` (i-b), (ii)) | `gwce`, `IsOptimalRecovery`, `IsNearOptimalRecovery`, `infoLowerBound`, `extensionConstant`, `propApp_scalar_affine`, `propApp_scalar_linear` |
| [`OptimalRecoveryNearOptimal.lean`](Papers/arxiv_2412_09894/OptimalRecoveryNearOptimal.lean) | Appendix (`PropApp` (i-a), (ii), (iii)) | `propAppFactor`, `propApp_complete_affine`, `propApp_complete_linear_of_zero_mem`, `propApp_complete_symmetric`, `propApp_finiteDimensional_affine` |
| [`OptimalRecoveryCounterexamples.lean`](Papers/arxiv_2412_09894/OptimalRecoveryCounterexamples.lean) | Appendix (`PropApp` sharpness) | `propApp_incomplete_counterexample`, `signedHalfIntegralCLM`, `finrank_quotient_ker_signedHalfIntegralCLM`, `forall_projection_ker_norm_gt_two` |
| [`OptimalRecovery.lean`](Papers/arxiv_2412_09894/OptimalRecovery.lean) | Sections 2 & 5 (`PropIndep`, `PropDep`, `SecConc`) | `indepModelSet`, `depModelSet`, `propIndep`, `propDep`, `isNearOptimalRecovery_l1_of_isOptimalRecovery_linfty`, `exists_affine_nearOptimal_dep_lp`, `exists_affine_optimal_noisy_linfty` |
| [`ConvexDuality.lean`](Papers/arxiv_2412_09894/ConvexDuality.lean) | Section 3.1 (`ThmMainDuality`, `Lem1`, `Lem2`) | `supportFun`, `approxSet`, `epsApproxSet`, `supportFun_approxSet`, `thmMainDuality_algebraic`, `thmMainDuality_topological`, `lem1_matrix_topological`, `lem2_topological`, `thmMainDuality_lorentz_counterexample` |
| [`DependentRecovery.lean`](Papers/arxiv_2412_09894/DependentRecovery.lean) | Sections 3.2–3.3 (`ThmAbs`, `ThmAbs4AppSet`, `ThmIntersection`) | `absProgramStrongFeasible`, `thmAbs_algebraic`, `thmAbs_topological`, `appSetProgramFeasible`, `thmAbs4AppSet`, `intersectionProgramFeasible`, `thmIntersection` |
| [`HilbertRecovery.lean`](Papers/arxiv_2412_09894/HilbertRecovery.lean) | Sections 1 & 4.1 (`CorResHil`, `ThmIntroHilb`) | `supportFun_approxSet_hilbert`, `hilbertProgramFeasible`, `corResHil`, `hilbertProgramFeasible_representer`, `rkhsIntroProgramFeasible`, `thmIntroHilb` |
| [`ContinuousRecovery.lean`](Papers/arxiv_2412_09894/ContinuousRecovery.lean) | Sections 1 & 4.2 (`CorCNonneg`, `ThmIntroCont`) | `nonnegContinuousCone`, `continuousNonnegProgramFeasible`, `corCNonneg`, `continuousIntroProgramFeasible`, `thmIntroCont`, `isNearOptimalRecovery_of_lower_upper_cert`, `truncToeplitz_posSemidef_of_nonneg` |
