# Informed Deep Hierarchical Classification: A Non-Standard Analysis Inspired Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lorenzo Fiaschi and Marco Cococcioni, *"Informed deep hierarchical
classification: a non-standard analysis inspired approach"* (`arXiv:2409.16956v2`, 2024), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms,
zero `sorry`, zero external megatheorems, and zero unproved conjecture hypotheses.

## Source & Attribution

- **Title**: *Informed deep hierarchical classification: a non-standard analysis inspired approach*
- **Author(s)**: Lorenzo Fiaschi, Marco Cococcioni
- **Copyright**: Copyright © 2024 Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present version of the manuscript.", retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16956 (`arXiv:2409.16956v2`); arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all mathematical definitions, propositions, theorems, corollaries,
  display examples, remarks, and architectural constructions in Section 1 (`⟨T, S, F⟩` tree
  hierarchies), Section 2 (`main.tex:115-218`), Sections 4.1-4.3 (`main.tex:281-802`), Section 5.1
  Figure 11 advantage skip-connection topology (`main.tex:882-891`), and Supplementary Section 1
  (`supplementary.tex:45-153`). Where a compiled statement in `arXiv:2409.16956v2` admits a
  mathematical counterexample under the paper's standing hypotheses, both a concrete counterexample
  on the shared paper carriers and the sharp repaired theorem are formalized and documented under
  `## Formalization Notes` below.
- **Empirical benchmark boundary**: Section 5 empirical training curves, test accuracy tables, and
  GPU wall-clock/memory measurements on CIFAR-10, CIFAR-100, and Fashion-MNIST
  (`main.tex:831-1243`, excluding the mathematical advantage-topology construction of Section 5.1
  Figure 11) are experimental evaluations rather than mathematical theorems and lie outside theorem
  scope.

## Module & Theorem Map

### Source-to-Lean Correspondence

| Source Item | TeX Location | Lean Declarations (`namespace Papers.arxiv_2409_16956`) |
| :--- | :--- | :--- |
| `⟨T, S, F⟩` tree hierarchy & coherency | `main.tex:79`, `main.tex:288`, `main.tex:926` | `TreeHierarchyLabels`, `IsCoherentLabelPath`, `TreeHierarchyLabels.ancestor`, `IsCoherentLabelPath.ancestor_eq`, `threeLevelBinaryHierarchy`, `isCoherentLabelPath_threeLevelBinaryCoherentPath` |
| Unnumbered Theorem ($\mathbb{E} \supset \mathbb{R}$ is a field, $\alpha \in \mathbb{E}$) | `main.tex:115-119` | `coeRingHom_injective`, `coeRingHom_strictMono`, `omega_notMem_range_coe`, `epsilon_notMem_range_coe`, `hyperreal_field_extension` |
| Definitions (Infinite, Finite, Infinitesimal) | `main.tex:123-133` | `IsInfinite`, `IsFinite`, `IsArchimedeanFinite`, `IsInfinitesimal`, `isInfinite_iff_not_exists_lt`, `isFinite_iff_exists_nat`, `isInfinitesimal_iff_not_exists_gt`, `magnitude_trichotomy`, `magnitude_disjoint` |
| Theorem 1 | `main.tex:137-140` | `starExt`, `starExt_coe`, `starExt_ofSeq`, `starExt_unique_of_ofSeq`, `exists_unique_starExt` |
| Unnumbered Alpha-Characterization Theorem | `main.tex:145-147` | `alpha_characterization`, `range_starExt_omega` |
| Section 2 Display Examples & Rational Identity | `main.tex:150-159` | `example_alpha_values`, `example_poly_omega`, `example_order_omega_epsilon`, `example_rational_source_ne`, `example_rational_repaired` |
| Definition (Monosemium) | `main.tex:161-163` | `omegaRpow`, `IsMonosemium`, `isMonosemium_mul`, `isInfinite_omegaRpow_iff`, `isInfinitesimal_omegaRpow_iff`, `isFinite_omegaRpow_iff` |
| Unnumbered Monosemium Series Corollary | `main.tex:165-170` | Refuted: `corollary_monosemium_series_counterexample`, `tendsto_eq_zero_of_order_convergent`; Repaired: `finite_sum_of_order_convergent`, `order_monosemium_leading_term` |
| Theorem 2 | `main.tex:176-182` | `hyperrealOrderRingElementaryEmbedding`, `transfer_orderRing_boundedFormula`, `transfer_orderRing_formula`, `transfer_orderRing_sentence`, `transfer_ultrapower_boundedFormula`, `transfer_ultrapower_formula`, `transfer_ultrapower_sentence` |
| Definition (LMOP) & Theorem 3 | `main.tex:191-218` | `lmop_iff_isSequentialLexMinOn`, `lmop_iff_mem_lexLevelSet`, `lmop_iff_isMinOn_hyperrealWeighted`, `lmop_iff_isMinOn_epsilonWeighted`, `theo_nsa_equivalence` |
| Dataset & Single-Sample HC LMOP (`\eqref{eq:dataset_lex_hc_problem}`, `\eqref{eq:lex_hc_problem}`) | `main.tex:297-316` | `singleSampleLoss`, `datasetMeanLoss`, `epsilonWeightedObj_datasetMeanLoss`, `dataset_lmop_iff_isMinOn_epsilonWeightedObj`, `single_sample_lmop_iff_isMinOn_epsilonWeightedObj` |
| Proposition 1 | `main.tex:326-358` | `LHDNNParams`, `LHDNNMultiParams`, `nsHybridLoss`, `nsHybridDatasetLoss`, `nsHybridMultiLoss`, `proposition1_general_exists`, `proposition1_ns_dhl`, `proposition1_ns_dhl_dataset`, `proposition1_ns_dhl_multiclass`, `threeLevelReluWitness_isLexMin` |
| Per-Level Readout Head Gradient Independence | `main.tex:375-378` | `hasGradientAt_shallowObjective_head`, `head_update_invariance_and_descent` |
| Theorem 4 | `main.tex:419-468` | Refuted: `theorem4_grad_zero_counterexample`; Repaired: `theorem4_repaired_step_iff`, `theorem4_repaired_eventually_step_iff`, `theorem4_repaired_le_step_iff`, `theorem4_corollary1_joint_witness` |
| Corollary 1 | `main.tex:470-517` | Refuted: `corollary1_equality_counterexample`, `corollary1_small_step_tie_counterexample`, `corollary1_finite_step_counterexample`; Repaired: `feasibleSphereZeroDirs`, `mem_feasibleSphereZeroDirs_of_nsPairObj_lt`, `corollary1_repaired_iff`, `corollary1_strict_descent_of_pos_rate` |
| Theorem 5 | `main.tex:555-661` | `shallowObjective`, `hasGradientAt_shallowObjective`, `frobenius_inner_eq_trace_transpose_mul`; Refuted: `theorem5_nonidempotent_counterexample`, `theorem5_nonlinear_curvature_counterexample`; Repaired: `theorem5_repaired_idempotent_first_order`, `theorem5_repaired_general_grad_proj` |
| Corollary 2 | `main.tex:665-697` | Refuted: `corollary2_localMin_localInjective_incompatible`, `corollary2_localMin_thetaS_localInjective_incompatible`, `corollary2_concrete_counterexample`; Repaired: `corollary2_repaired_frobenius_max`, `corollary2_repaired_isolated_min` |
| Proposition 2 & Hidden-Dim Remark | `main.tex:722-765` | `prop2_repaired_multiobjective`, `prop2_repaired_multiobjective_general_grad_proj`, `kernelProj_eq_zero_iff_rank_eq`, `prop2_hidden_dim_remark` |
| Detached Projection & Advantage Topologies (Figs. 4-6, 11) | `main.tex:709-720`, `main.tex:882-891` | `detachedForwardProj`, `detachedForwardProj_self`, `hasGradientAt_shallowObjective_detached`, `advantageLogits`, `advantageLogits_self`, `hasGradientAt_advantageLogits_zero`, `hasGradientAt_advantageLogits_succ`, `three_level_projected_relu_witness` |
| Proposition 3 & Theorem 6 | `main.tex:775-796`, `supplementary.tex:45-153` | `deepForward`, `deepObjective`, `hasGradientAt_deepObjective_layer`, `hasDerivAt_deepObjective_update`; Refuted: `prop3_thm6_two_layer_counterexample`; Iff & Repairs: `mul_gram_mul_kernelProj_eq_zero_iff`, `prop3_repaired_deepObjective_gram_invariant`, `thm6_repaired_deepObjective_gram_invariant`, `thm6_repaired_deepObjective_scaledOrthogonal_relu`, `thm6_repaired_deepObjective_layerwise_jacobian`, `two_layer_non_gram_layerwise_jacobian_witness`, `three_layer_deep_hdnn_witness` |

### Paper Modules (`namespace Papers.arxiv_2409_16956`)

- [`Papers/arxiv_2409_16956.lean`](Papers/arxiv_2409_16956/): Top-level umbrella re-exporting all
  five paper modules.
- [`NonstandardBackground.lean`](Papers/arxiv_2409_16956/NonstandardBackground.lean) (Section 2, `main.tex:115-218`):
  Ordered field extension `Hyperreal.coeRingHom : ℝ →+*o ℝ*`, magnitude classification
  (`IsInfinite`, `IsFinite`, `IsArchimedeanFinite`, `IsInfinitesimal`) via `ArchimedeanClass`,
  Function Extension (`starExt`, `exists_unique_starExt`), Alpha-Characterization
  (`alpha_characterization`, `range_starExt_omega`), displayed hyperreal values and rational
  identity (`example_alpha_values`, `example_poly_omega`, `example_order_omega_epsilon`,
  `example_rational_source_ne`, `example_rational_repaired`), monosemia and countable series
  collapse (`omegaRpow`, `IsMonosemium`, `tendsto_eq_zero_of_order_convergent`,
  `finite_sum_of_order_convergent`, `corollary_monosemium_series_counterexample`,
  `order_monosemium_leading_term`), ordered-ring and ultrapower Transfer Principles, and LMOP
  hyperreal scalarization (`theo_nsa_equivalence`).
- [`LexicographicHybrid.lean`](Papers/arxiv_2409_16956/LexicographicHybrid.lean) (Sections 4.1-4.3, `main.tex:281-517`):
  Tree-structured classification hierarchies (`TreeHierarchyLabels`, `IsCoherentLabelPath`,
  `threeLevelBinaryHierarchy`), sample and dataset losses (`singleSampleLoss`, `datasetMeanLoss`,
  `epsilonWeightedObj_datasetMeanLoss`), LH-DNNs and Proposition 1 (`LHDNNParams`,
  `LHDNNMultiParams`, `proposition1_ns_dhl`, `proposition1_ns_dhl_dataset`,
  `proposition1_ns_dhl_multiclass`, `threeLevelReluWitness`, `threeLevelMultiReluWitness`), and
  Theorem 4 / Corollary 1 secondary-gradient theory (`theorem4_grad_zero_counterexample`,
  `theorem4_repaired_step_iff`, `theorem4_repaired_eventually_step_iff`,
  `theorem4_repaired_le_step_iff`, `feasibleSphereZeroDirs`, `corollary1_equality_counterexample`,
  `corollary1_small_step_tie_counterexample`, `corollary1_finite_step_counterexample`,
  `corollary1_repaired_iff`, `theorem4_corollary1_joint_witness`).
- [`ProjectedGradient.lean`](Papers/arxiv_2409_16956/ProjectedGradient.lean) (Section 4.3 shallow LH-DNNs,
  `main.tex:375-378, 544-772`):
  Shallow readout objective `shallowObjective`, shared and head Frobenius gradients
  (`hasGradientAt_shallowObjective`, `hasGradientAt_shallowObjective_head`,
  `head_update_invariance_and_descent`), trace identity `frobenius_inner_eq_trace_transpose_mul`,
  Theorem 5 counterexamples and idempotent / post-Jacobian projection repairs
  (`theorem5_nonidempotent_counterexample`, `theorem5_nonlinear_curvature_counterexample`,
  `theorem5_repaired_idempotent_first_order`, `theorem5_repaired_general_grad_proj`), Corollary 2
  incompatibility and Frobenius optimality repairs (`corollary2_localMin_localInjective_incompatible`,
  `corollary2_localMin_thetaS_localInjective_incompatible`, `corollary2_concrete_counterexample`,
  `corollary2_repaired_frobenius_max`, `corollary2_repaired_isolated_min`), and Proposition 2
  multi-objective extensions plus exact hidden-dimension rank equivalences
  (`prop2_repaired_multiobjective`, `prop2_repaired_multiobjective_general_grad_proj`,
  `kernelProj_eq_zero_iff_rank_eq`, `prop2_hidden_dim_remark`).
- [`DeepNetworks.lean`](Papers/arxiv_2409_16956/DeepNetworks.lean) (Section 4.3 deep LH-DNNs and
  `supplementary.tex:45-153`):
  Recursive `L`-layer forward pass (`deepForward`, `deepObjective`, `deepLayerInput`, `deepPreAct`,
  `deepBackpropVec`), inductive layerwise Frobenius gradient (`hasGradientAt_deepObjective_layer`),
  joint multi-layer directional derivatives (`hasDerivAt_deepObjective_update`), Proposition 3 and
  Theorem 6 two-layer output-projection counterexample (`prop3_thm6_two_layer_counterexample`),
  exact Gram-invariance equivalence (`mul_gram_mul_kernelProj_eq_zero_iff`), Gram-invariant repairs
  (`prop3_repaired_deepObjective_gram_invariant`, `thm6_repaired_deepObjective_gram_invariant`),
  and unconditional layerwise-Jacobian projection repair
  (`thm6_repaired_deepObjective_layerwise_jacobian`, `two_layer_non_gram_layerwise_jacobian_witness`).
- [`DeepTopologies.lean`](Papers/arxiv_2409_16956/DeepTopologies.lean) (Figures 4-6 detached forward projection, Section 5.1
  Figure 11 advantage topology, and callback-free deep ReLU descent):
  Detached forward-projection blocks (`detachedForwardProj`, `detachedForwardProj_self`,
  `hasGradientAt_shallowObjective_detached`), advantage skip-connection logits (`advantageLogits`,
  `advantageLogits_self`, `hasGradientAt_advantageLogits_zero`, `hasGradientAt_advantageLogits_succ`),
  coordinatewise ReLU differentiability and 3-level witness (`reluVec`, `reluGrad`,
  `diagonal_reluGrad_mul_self`, `hasFDerivAt_reluVec`, `three_level_projected_relu_witness`), and
  callback-free deep scaled-orthogonal active-ReLU Theorem 6
  (`thm6_repaired_deepObjective_scaledOrthogonal_relu`, `three_layer_deep_hdnn_witness`).

### Reusable `PaperLib` Modules

- [`PaperLib/Optimization/Multiobjective/Lexicographic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Multiobjective/Lexicographic.lean):
  Lexicographic minimality (`Multiobjective.IsLexMinOn`), recursive level sets and sequential
  lexicographic optimality (`Multiobjective.lexLevelSet`, `Multiobjective.IsSequentialLexMinOn`),
  Pareto efficiency links, and non-Archimedean / hyperreal scalarization equivalences
  (`Multiobjective.nonArchWeightedObj`, `Multiobjective.hyperrealWeightedObj`,
  `Multiobjective.epsilonWeightedObj`).
- [`PaperLib/LinearAlgebra/Matrix/KernelProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/KernelProjection.lean):
  Orthogonal projector `Matrix.kernelProj A := 1 - A.pinv * A` onto `ker(A *ᵥ ·)` via the
  Moore–Penrose pseudoinverse `Matrix.pinv`, idempotence, self-adjointness, kernel/range
  characterization, full-row-rank Gram-inverse formula `1 - Aᵀ * (A * Aᵀ)⁻¹ * A`, rank-nullity
  dimension identity, commutator characterization `Matrix.commute_kernelProj_iff_exists_mul_eq`,
  and Cauchy–Schwarz optimality on `ker(A *ᵥ ·)`.

## Formalization Notes

Every item below records a mathematical discrepancy in a compiled statement of
`main.tex` or `supplementary.tex`
(`arXiv:2409.16956v2`) under the paper's standing hypotheses, backed by both a compiled public
counterexample theorem on the shared paper carriers and a proved repaired theorem inside
`namespace Papers.arxiv_2409_16956`.

---

### 1. Rational Evaluation Display in Section 2 (`main.tex:157-159`)

- **Source statement (`main.tex:158`)**: Immediately after the unnumbered Alpha-Characterization
  theorem, the illustrative display asserts
  $$\frac{8.06\alpha^2 + 4.28 - 2.08\eta^3}{6.2\alpha^3 - 5.2} = 1.3 + 0.4\eta^3,$$
  where $\alpha$ is infinite positive and $\eta = \alpha^{-1}$.
- **Discrepancy**: Because the numerator has degree $2$ in $\alpha$ while the denominator has degree
  $3$ in $\alpha$, the left-hand side is a positive infinitesimal (strictly less than $1$), whereas
  the right-hand side $1.3 + 0.4\eta^3$ exceeds $1$. Noting that $1.3 \times 6.2 = 8.06$ and
  $1.3 \times (-5.2) + 2.48 = -4.28$ while $(0.4\eta^3)(6.2\alpha^3 - 5.2) = 2.48 - 2.08\eta^3$,
  the display contains a typographical exponent and sign slip in the leading numerator terms
  $8.06\alpha^3 - 4.28$.
- **Counterexample and repair (`NonstandardBackground.lean`)**:
  - Counterexample: `Papers.arxiv_2409_16956.example_rational_source_ne` proves that
    $((8.06\omega^2 + 4.28 - 2.08\varepsilon^3) / (6.2\omega^3 - 5.2)) \neq 1.3 + 0.4\varepsilon^3$
    in `ℝ*`.
  - Repair: `Papers.arxiv_2409_16956.example_rational_repaired` proves the exact algebraic
    identity $((8.06\omega^3 - 4.28 - 2.08\varepsilon^3) / (6.2\omega^3 - 5.2)) = 1.3 +
    0.4\varepsilon^3$ in `ℝ*`.

---

### 2. Unnumbered Monosemium Series Corollary in Section 2 (`main.tex:165-170`)

- **Source statement (`main.tex:165-170`)**: Following the definition of a monosemium
  $\xi = r\alpha^k$ ($r, k \in \mathbb{R}$), the unnumbered corollary states that every
  $\xi \in \mathbb{E}$ admits sequences $\{r_i\}_{i=1}^\infty \subset \mathbb{R}$ and
  $\{k_i\}_{i=1}^\infty \subset \mathbb{R}$ with $k_i > k_j$ for all $i > j$ such that
  $\xi = \sum_{i=1}^\infty r_i \alpha^{k_i}$.
- **Discrepancy**: Beyond the reversed exponent-order convention ($k_i > k_j$ vs. strictly
  decreasing exponents $k_1 > k_2 > \cdots$ in Hahn/Levi-Civita series), in any countable
  ultrapower $\mathbb{E} = \mathbb{R}^* = \mathbb{R}^{\mathbb{N}} / \mathcal{U}$ positive
  infinitesimals have no countable neighborhood base at $0$: for any sequence $(a_n)$ of nonzero
  hyperreals, diagonalization constructs a positive infinitesimal strictly below every $|a_n|$.
  Consequently, every countable series whose partial sums converge in the order topology of
  $\mathbb{R}^*$ has eventually zero terms and collapses to a finite sum. Moreover,
  ${}^*\!\exp(-\omega)$ is strictly positive yet infinitesimal relative to $\omega^k$ for every
  real exponent $k \in \mathbb{R}$, so it equals no finite sum of monosemia.
- **Counterexample and repair (`NonstandardBackground.lean`)**:
  - Counterexample: `Papers.arxiv_2409_16956.corollary_monosemium_series_counterexample` (built on
    `Papers.arxiv_2409_16956.tendsto_eq_zero_of_order_convergent` and
    `Papers.arxiv_2409_16956.archimedeanClassMk_omegaRpow_lt_starExt_exp_neg_omega`) proves that
    in the canonical order topology of `ℝ*`, not every $\xi \in \mathbb{R}^*$ admits a convergent
    countable monosemium series $\sum_i r_i \omega^{k_i}$ (whether $k$ is strictly increasing,
    strictly decreasing, arbitrary, or summed via `HasSum`).
  - Repair: `Papers.arxiv_2409_16956.finite_sum_of_order_convergent` characterizes
    order-convergent countable series in `ℝ*` as eventually-zero finite sums, and
    `Papers.arxiv_2409_16956.order_monosemium_leading_term` proves that every nonempty finite sum
    of distinct-exponent nonzero monosemia shares the exact `ArchimedeanClass` and normalized
    standard part of its unique highest-exponent leading term.

---

### 3. Vanishing Secondary Gradient in Theorem 4 (`\label{theo:secondary_grad_at_opt}`, `main.tex:419-468`)

- **Source statement (`main.tex:419-426`)**: For $f_1, f_2 \in \mathcal{C}^1(\mathbb{R}^n)$,
  $f(x) \coloneqq f_1(x) + f_2(x)\eta$, and $\overline{x} \in \mathbb{R}^n$ a local minimum for
  $f_1$ that is not a local minimum for $f_2$, for sufficiently small $\lambda \in \mathbb{R}^+$,
  $\nabla_x f|_{\overline{x}}$ identifies a standard improving direction for $f$ at $\overline{x}$
  if and only if $f_1(\overline{x} - \lambda \nabla_x f_2|_{\overline{x}}) = f_1(\overline{x})$.
- **Discrepancy**: In the proof (`main.tex:449-453` and `main.tex:490`), strict decrease
  $f_2(\overline{x} - \lambda \nabla_x f_2|_{\overline{x}}) < f_2(\overline{x})$ requires
  $\nabla_x f_2|_{\overline{x}} \neq 0$, which does not follow from $\overline{x}$ not being a local
  minimum of $f_2$: a $\mathcal{C}^1$ function can have a stationary maximum, saddle, or inflection
  point with $\nabla_x f_2|_{\overline{x}} = 0$ (for example $f_1(x) = x^2$ and $f_2(x) = -x^2$ at
  $\overline{x} = 0$), in which case $f_1(\overline{x} - \lambda \nabla_x f_2|_{\overline{x}}) =
  f_1(\overline{x})$ holds identically for all $\lambda > 0$ while
  $f(\overline{x} - \lambda \nabla_x f_2|_{\overline{x}}) = f(\overline{x})$ never strictly
  improves $f$.
- **Counterexample and repair (`LexicographicHybrid.lean`)**:
  - Counterexample: `Papers.arxiv_2409_16956.theorem4_grad_zero_counterexample` proves on
    `nsPairObj` over `EuclideanSpace ℝ (Fin 1)` that for $f_1(x) = x_0^2$ and $f_2(x) = -x_0^2$ at
    $x_0 = 0$, $f_1, f_2 \in \mathcal{C}^\infty$, $x_0$ is a global (hence local) minimum of $f_1$
    and not a local minimum of $f_2$, and $f_1(x_0 - \lambda \nabla f_2(x_0)) = f_1(x_0)$ for all
    $\lambda > 0$, yet `nsPairObj` never strictly decreases for any $\lambda > 0$.
  - Repair: Under $\nabla f_2(x_0) \neq 0$, `Papers.arxiv_2409_16956.theorem4_repaired_step_iff`,
    `Papers.arxiv_2409_16956.theorem4_repaired_eventually_step_iff`, and
    `Papers.arxiv_2409_16956.theorem4_repaired_le_step_iff` prove both the pointwise-eventual and
    filter-germ equivalences on $\mathcal{N}_{>0}(0)$ (with non-vacuity verified in
    `Papers.arxiv_2409_16956.theorem4_corollary1_joint_witness`).

---

### 4. Zero-Alignment Curvature, Tie-Breaking, and Finite-Step Nonlinearity in Corollary 1 (`\label{cor:secondary_grad_at_opt}`, `main.tex:470-517`)

- **Source statement (`main.tex:470-481`, `main.tex:492-514`)**: Under the hypotheses of Theorem 4,
  $\overline{\delta} \in S^{n-1} \cup \{0\}$ identifies the standard direction of maximum
  improvement for $f$ at $\overline{x}$ if and only if
  $\overline{\delta} \in \arg\max_{\delta \in \Delta_{f_1}} \langle \delta, \nabla_x
  f_2|_{\overline{x}} \rangle$, where
  $\Delta_{f_1} = \{\delta \in S^{n-1} \cup \{0\} \mid f_1(\overline{x} - \lambda\delta) =
  f_1(\overline{x})\}$ for arbitrarily small $\lambda > 0$; the proof also asserts
  (`main.tex:492-500`) that $\langle \overline{\delta}, \nabla_x f_2|_{\overline{x}} \rangle \ge 0$
  implies $f(\overline{x} - \lambda \overline{\delta}) \le f(\overline{x})$.
- **Discrepancy**:
  1. When $\max_{\delta \in \Delta_{f_1}} \langle \delta, \nabla_x f_2|_{\overline{x}} \rangle = 0$,
     a unit direction $\overline{\delta} \in \Delta_{f_1}$ with $\langle \overline{\delta}, \nabla_x
     f_2|_{\overline{x}} \rangle = 0$ can strictly increase $f_2$ (and hence $f$) for every
     $\lambda > 0$ due to positive second-order curvature along $\Delta_{f_1}$.
  2. Even when $\max_{\delta \in \Delta_{f_1}} \langle \delta, \nabla_x f_2|_{\overline{x}} \rangle
     > 0$, if $\Delta_{f_1}$ admits tied first-order maximizers (e.g., $f_1(x_0, x_1) = x_0^2
     x_1^2$), positive second-order curvature along one maximizer makes another feasible maximizer
     achieve strictly smaller $f(\overline{x} - \lambda \delta)$ for **every** $\lambda > 0$; and at
     any fixed finite step such as $\lambda = 1$, nonlinear terms can beat even a unique sphere
     maximizer. Maximizing $\langle \delta, \nabla_x f_2|_{\overline{x}} \rangle$ instead
     characterizes maximizing the *first-order directional decrease rate* as $\lambda \to 0^+$.
- **Counterexamples and repair (`LexicographicHybrid.lean`)**:
  - Counterexamples on `feasibleSphereZeroDirs` and `nsPairObj` (`EuclideanSpace ℝ (Fin 2)`):
    `Papers.arxiv_2409_16956.corollary1_equality_counterexample` ($f_1(x_0, x_1) = x_0^2$,
    $f_2(x_0, x_1) = x_1^2 - x_0$) exhibits $\overline{\delta} = e_1 \in
    \mathrm{feasibleSphereZeroDirs}\,f_1\,0$ maximizing $\langle \cdot, \nabla f_2(0) \rangle$ at
    $0$ while strictly increasing `nsPairObj` for all $\lambda > 0$;
    `Papers.arxiv_2409_16956.corollary1_small_step_tie_counterexample` ($f_1(x_0, x_1) =
    (x_0 x_1)^2$, $f_2(x_0, x_1) = x_0 + x_1 + x_0^2$) exhibits $\overline{\delta} = e_0 \in
    \mathrm{feasibleSphereZeroDirs}\,f_1\,0$ maximizing $\langle \cdot, \nabla f_2(0) \rangle$ at
    $1 > 0$ while $\delta' = e_1 \in \mathrm{feasibleSphereZeroDirs}\,f_1\,0$ achieves strictly
    smaller `nsPairObj` for **every** $\lambda > 0$; and
    `Papers.arxiv_2409_16956.corollary1_finite_step_counterexample` refutes fixed-step optimality
    at $\lambda = 1$.
  - Repair: `Papers.arxiv_2409_16956.corollary1_repaired_iff` (together with
    `Papers.arxiv_2409_16956.mem_feasibleSphereZeroDirs_of_nsPairObj_lt`,
    `Papers.arxiv_2409_16956.corollary1_strict_descent_of_pos_rate`, and
    `Papers.arxiv_2409_16956.corollary1_strict_improvement_vs_dir`) proves the exact
    bidirectional first-order hyperreal rate characterization on `feasibleSphereZeroDirs`.

---

### 5. Non-Idempotent Activation Jacobians and Nonlinear Curvature in Theorem 5 (`\label{theo:secondary_grad_at_opt_12dnn}`, `main.tex:555-661`) and Proposition 2 (`\label{prop:mobj}`, `main.tex:722-760`)

- **Source statement (`main.tex:555-629`, `main.tex:722-760`)**: For the shallow network
  $f_i(\theta_i, \theta_s; x) = \mathcal{L}_i(\langle \theta_i, \rho(\theta_s x)\rangle)$ with
  $\mathcal{L}_i, \rho \in \mathcal{C}^1$, $k = \theta_s x$, diagonal Jacobian $\rho'_k$, and
  orthogonal projector $P_A = I - A^\top (A A^\top)^{-1} A$, the projected gradient
  $\overline{\delta} \coloneqq \nabla_{\theta_s} f_2|_{(P_{\overline{\theta}_1^\top \rho'_k}
  \overline{\theta}_2, \overline{\theta}_s, x)} = \varepsilon \rho'_k P_{\overline{\theta}_1^\top
  \rho'_k} \overline{\theta}_2 x^\top$ is asserted to satisfy $\overline{\theta}_1^\top \rho'_k
  \overline{\delta} = 0$ (`main.tex:612`, `main.tex:626`) and
  $f_1(\overline{\theta}_1, \overline{\theta}_s - \lambda \overline{\delta}; x) =
  f_1(\overline{\theta}_1, \overline{\theta}_s; x)$ (`main.tex:582`), with Proposition 2 extending
  this to $n > 2$ objectives.
- **Discrepancy**:
  1. At `main.tex:626`, the proof rewrites $\overline{\theta}_1^\top \rho'_k \varepsilon \rho'_k
     P_{\overline{\theta}_1^\top \rho'_k} \overline{\theta}_2 x^\top$ as $\varepsilon
     (\overline{\theta}_1^\top \rho'_k P_{\overline{\theta}_1^\top \rho'_k}) \rho'_k
     \overline{\theta}_2 x^\top = 0$ by commuting the diagonal matrix $D \coloneqq \rho'_k$ past
     $P \coloneqq P_{\overline{\theta}_1^\top D}$. While idempotent diagonal matrices $D^2 = D$
     (such as smooth points of ReLU) satisfy $D P_{\overline{\theta}_1^\top D} =
     P_{\overline{\theta}_1^\top D} D$, a diagonal matrix $D$ with distinct nonzero entries does not
     commute with $P$ when $\overline{\theta}_1$ mixes eigenspaces of $D$, yielding
     $\overline{\theta}_1^\top D \overline{\delta} \neq 0$ and negative secondary alignment.
  2. Even when $D = I$ so $\overline{\theta}_1^\top D \overline{\delta} = 0$ holds, exact
     finite-step invariance of $f_1$ requires local affinity of $\rho$ near $k = \overline{\theta}_s
     x$; for smooth nonlinear $\rho$, second-order curvature perturbs $f_1$ at order $O(\lambda^2)$
     (`main.tex:594`).
- **Counterexamples and repairs (`ProjectedGradient.lean`)**:
  - Counterexamples on `shallowObjective`, `projectedUpdate`, `rowProjMatrix`, and `nsCombine`:
    `Papers.arxiv_2409_16956.theorem5_nonidempotent_counterexample` ($D = \mathrm{diag}(1, 2)$,
    $\theta_1 = \theta_2 = (1, 1)$) proves $(D \theta_1) \cdot (\overline{\delta} x) = -2/5 \neq 0$,
    $\langle \overline{\delta}, \nabla f_2 \rangle_F = -2/5 < 0$, and strict increase of both $f_1$
    and `nsCombine` for every $t > 0$; and
    `Papers.arxiv_2409_16956.theorem5_nonlinear_curvature_counterexample` ($\rho(k_0, k_1) =
    (k_0 + k_0^2, k_1 + k_1^2)$ at $k = 0$ where $D = I$) proves $f_1(\theta_s - t\overline{\delta})
    = 4t^4 > 0$ and strict increase of `nsCombine` for every $t > 0$.
  - Repairs: `Papers.arxiv_2409_16956.theorem5_repaired_idempotent_first_order` and
    `Papers.arxiv_2409_16956.prop2_repaired_multiobjective` prove first-order orthogonality,
    nonnegative self-alignment, and exact hyperreal descent under local affinity whenever $D^2 = D$
    (instantiated for ReLU in `Papers.arxiv_2409_16956.diagonal_reluGrad_mul_self` and
    `Papers.arxiv_2409_16956.three_level_projected_relu_witness`); while
    `Papers.arxiv_2409_16956.theorem5_repaired_general_grad_proj` and
    `Papers.arxiv_2409_16956.prop2_repaired_multiobjective_general_grad_proj` prove the
    unconditional repair for arbitrary diagonal $D$ by projecting post-Jacobian sensitivities
    $P (D \overline{\theta}_i)$.

---

### 6. Local Injectivity vs. Local Minimality in Corollary 2 (`\label{cor:secondary_grad_at_opt_12dnn}`, `main.tex:665-697`)

- **Source statement (`main.tex:665-668`)**: Under the hypotheses of Theorem 5
  ($\mathcal{L}_1, \rho \in \mathcal{C}^1$), assume $(\overline{\theta}_1, \overline{\theta}_s, x,
  y_1)$ is a local minimum for $f_1$ and $\mathcal{L}_1$ is locally injective at
  $(\overline{\theta}_1, \overline{\theta}_s, x, y_1)$; then $\overline{\delta}$ in
  `\eqref{eq:delta_compact_def}` is the maximum improving direction for $f$.
- **Discrepancy**: On $\mathbb{R}$, no continuous scalar loss $\mathcal{L}_1 : \mathbb{R} \to
  \mathbb{R}$ can simultaneously be locally injective around $u_0 = \langle \overline{\theta}_1, z
  \rangle$ and achieve a local minimum of $f_1$ — either jointly in $(\theta_1, \theta_s)$ whenever
  $z = \rho(\overline{\theta}_s x) \neq 0$, or in $\theta_s$ alone whenever $x \neq 0$ and the row
  constraint $D \overline{\theta}_1 \neq 0$ has full row rank: by the intermediate value theorem,
  local injectivity around $u_0$ forces strictly smaller values $\mathcal{L}_1(u) <
  \mathcal{L}_1(u_0)$ on one side of $u_0$. What the proof actually uses at `main.tex:673-675` is
  that $u_0$ is an *isolated level-set point* ($\mathcal{L}_1(u) = \mathcal{L}_1(u_0) \iff u = u_0$
  locally, as holds at any strict local minimum such as $(u - y_1)^2$), together with local
  affinity of $\rho$ and $D^2 = D$.
- **Counterexamples and repairs (`ProjectedGradient.lean`)**:
  - Counterexamples: `Papers.arxiv_2409_16956.corollary2_localMin_localInjective_incompatible`
    (joint $(\theta_1, \theta_s)$ local minimum when $z \neq 0$),
    `Papers.arxiv_2409_16956.corollary2_localMin_thetaS_localInjective_incompatible` ($\theta_s$
    local minimum when $x \neq 0$ and $D \theta_1 \neq 0$), and the concrete $\mathcal{C}^\infty$
    network `Papers.arxiv_2409_16956.corollary2_concrete_counterexample` prove the mutual
    incompatibility on `shallowObjective`.
  - Repairs: `Papers.arxiv_2409_16956.corollary2_repaired_frobenius_max` and
    `Papers.arxiv_2409_16956.corollary2_repaired_isolated_min` prove that for any $\ell'_2 \neq 0$
    under an isolated minimum of $L_1$ and local affinity of $\rho$, the normalized projected
    direction maximizes $\langle \Delta, \nabla_{\theta_s} f_2 \rangle_F$ over both
    $\{\|\Delta\|_F \le 1 : A(\Delta x) = 0\}$ and the loss-preserving Frobenius sphere.

---

### 7. Output-Space Projection in Deep Shared Networks: Proposition 3 and Theorem 6 (`\label{prop:deep}`, `main.tex:775-786`, `supplementary.tex:45-153`; `\label{theo:HDNN}`, `main.tex:793-796`)

- **Source statement (`main.tex:775-786`, `main.tex:793-796`, `supplementary.tex:48-153`)**:
  Proposition 3 states that when $z$ is produced by a stack of $L > 1$ shared hidden layers
  $\rho(\theta_{s_1} \rho(\cdots \rho(\theta_{s_L} x)))$, the output-space projected gradient
  $\nabla_{\theta_s} f_2|_{(P_{\overline{\theta}_1^\top \rho'_{k_1}} \overline{\theta}_2,
  \overline{\theta}_s, x)}$ is a standard improving direction for $f$; Theorem 6 combines
  Propositions 2 and 3 for arbitrarily deep multi-head LH-DNNs equipped with output-space
  projectors $P_{A^{(i)}}$.
- **Discrepancy**: In `supplementary.tex:80` (for $L = 2$) and `supplementary.tex:141` (for
  $L > 2$), the inductive proof asserts that $\overline{\theta}_1^\top \rho'_{k_1}
  (\overline{\theta}_{s_1} \rho'_{k_2} \cdots \overline{\theta}_{s_1}^\top \rho'_{k_1}
  P_{\overline{\theta}_1^\top \rho'_{k_1}}) = 0$ because $P \coloneqq P_{\overline{\theta}_1^\top
  \rho'_{k_1}}$ maps into $\ker(A)$. However, left-multiplication by the layer-propagation Gram
  operator $S_\ell S_\ell^\top$ annihilates $\mathrm{range}(P)$ under $A$ ($A S_\ell S_\ell^\top P
  = 0$) **if and only if** $\mathrm{rowspan}(A)$ is $S_\ell S_\ell^\top$-invariant
  ($\exists C_\ell,\, A S_\ell S_\ell^\top = C_\ell A$). For generic non-orthogonal hidden weights,
  $S_\ell S_\ell^\top P \overline{\theta}_2$ acquires a nonzero component along $A^\top$, causing
  updates to deeper shared layers to increase higher-priority losses.
- **Counterexample, iff characterization, and repairs (`DeepNetworks.lean`, `DeepTopologies.lean`)**:
  - Counterexample: `Papers.arxiv_2409_16956.prop3_thm6_two_layer_counterexample` constructs an
    explicit two-layer linear network ($s_1 = \bigl[\begin{smallmatrix} 1 & 0 \\ 1 & 1
    \end{smallmatrix}\bigr]$, $s_2 = 0$, $x = (1)$, $\theta_1 = (1, 0)$, $\theta_2 = (0, 1)$,
    $L_1(u) = u^2$, $L_2(u) = u$) at a global minimum of $f_1$, proving $\theta_1 \cdot
    (s_1 (\delta_2 x)) = 1 \neq 0$ and strict increase of both $f_1$ and `nsCombine` for every
    $t > 0$.
  - Exact iff characterization and repairs:
    `Papers.arxiv_2409_16956.mul_gram_mul_kernelProj_eq_zero_iff` proves
    $A (S S^\top P_A) = 0 \iff \exists C,\, A (S S^\top) = C A$;
    `Papers.arxiv_2409_16956.thm6_repaired_deepObjective_gram_invariant` and
    `Papers.arxiv_2409_16956.prop3_repaired_deepObjective_gram_invariant` prove Theorem 6 and
    Proposition 3 on `deepObjective` under Gram invariance;
    `Papers.arxiv_2409_16956.thm6_repaired_deepObjective_scaledOrthogonal_relu`
    (`DeepTopologies.lean`) proves callback-free exact finite-step primary invariance and strict
    hyperreal descent across $(L + 1)$ scaled-orthogonal active ReLU layers (instantiated in
    `Papers.arxiv_2409_16956.three_layer_deep_hdnn_witness`); and
    `Papers.arxiv_2409_16956.thm6_repaired_deepObjective_layerwise_jacobian` proves an
    unconditional repair for arbitrary weights via layerwise Jacobian projection (instantiated on
    the non-Gram-invariant counterexample network in
    `Papers.arxiv_2409_16956.two_layer_non_gram_layerwise_jacobian_witness`).
