# Injectivity Capacity Upper Bounds for Deep ReLU Networks (`arXiv:2412.19677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"* (`arXiv:2412.19677v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Deep ReLU networks -- injectivity capacity upper bounds*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2024 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19677 (`arXiv:2412.19677v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Results

All analytic statements, algebraic reformulations, continuum Gaussian comparison theorems, concentration estimates, closed-form Gaussian saddle-point integrals, unconditional plain and partially lifted Random Duality Theory (RDT) bridges, multi-layer injectivity admissibility constructions, and end-to-end `injectivityCapacity` upper bounds from `arXiv:2412.19677v1` (Sections 2–5) are formalized and proved under standard Lean axioms:

- **2-layer, 3-layer, and general `(d + 2)`-layer algebraic injectivity criteria** (Lemma 1 in Section 3.1, Lemma 2 in Section 3.1.1, and Section 3.2): `isTypicallyInjectiveByMode_two_of_fRp2_pos`, `isTypicallyInjectiveByMode_three_of_fRp3_pos`, `isTypicallyInjectiveByMode_succ_of_fRpMulti_pos`, proved via almost-sure separation on finite unions of prefix subspaces (`ae_reluVec_injOn_biUnion_of_finrank_le`) and asymptotic vanishing of the weak-mode boundary event (`measureReal_activeSupportCard_reluVec_mulVec_eq_le`).
- **Plain RDT comparison, `O(1 / √n)` concentration, and injectivity** (Theorem 1 in Section 3.1, Theorem 2 in Section 3.1.1, and Section 3.2): continuum Gordon minimax comparison on operator-norm ball domains, proved unconditionally in terms of `phi0TwoBall`, `phi0ThreeBall`, `phi0MultiBall` and unconditional single-letter saddle-point objectives `rdtObjective2`, `rdtObjective3`, `rdtObjectiveMulti`.
- **Partially lifted (pl) RDT comparison and injectivity** (Theorem 3 in Section 4.1 and general `(d + 2)`-layer Section 4.2): exponential-moment continuum Gordon comparison with variance gap, closed-form one- and two-dimensional Gaussian MGF evaluations (`fq2Lift`, `fq1Lift`), spherical saddle-point calculus (`gammaSphHat`, `sSup_sphSaddleObj_eq`), and unconditional injectivity bridges in terms of `plRdtObjective2` and `plRdtObjectiveMulti`.
- **1-layer admissibility and constructive non-vacuity**: proves that 1-layer Gaussian ReLU networks are typically globally injective for expansion ratios `α₁ > 6 / (1 + fq2 1)`, constructs `IsInjectivelyAdmissible` expansion profiles at every depth `L : ℕ`, and establishes non-vacuous `injectivityCapacity` upper bounds (`exists_capacity_upper_bound_two`, `exists_capacity_upper_bound_multi`).
- **Source boundary conditions and repairs**: minor statement and derivation discrepancies identified while formalizing `arXiv:2412.19677v1` are documented with machine-checked counterexamples and sharp repairs in `## Formalization Notes` below.

**Numerical tables and Section 5 remarks**: Tables `tab:tab0`–`tab:tab8` present floating-point numerical optimization outputs (`6.7004`, `8.267`, `8.264`, `9.49`, `10.124`, `12.350`, `12.183`, `17.13`, and dual multipliers) computed numerically in the paper rather than proved analytically; numerical solver outputs and speculative remarks on future extensions (Section 5) are not formalized as theorems.

## Formalization Notes

The following boundary conditions and minor typographical discrepancies were noted while formalizing Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"* (`arXiv:2412.19677v1`, `injdeeprelunet.tex`), each accompanied by machine-checked counterexamples and sharp repairs:

1. **Unconstrained random dual infima (`injdeeprelunet.tex:1244-1248`, `1687-1691`, `2155-2162`, `(eq:ta16)`, `(eq:3layta16)`, `(eq:plta16)`)**:
   The random dual minimization constrains only `‖x‖₂ = 1` and `f_{inj}(t) < 0` without norm bounds on the intermediate slack vectors `z, t` (or `z, t, t^{(1)}`). On the positive-measure Gaussian event `unbddDualEvent2` (`h^{(2)}_0 < -2√m₀ - 2‖g^{(2)}‖₂`), taking `z = c e₀` (`c → +∞`) and `t = 0` sends the inner spherical supremum of `phiRd2` to `-∞` (`measureReal_unbddDualEvent2_pos`, `exists_sSup_phiRd2_lt_of_mem_unbddDualEvent2`, `not_bddBelow_phiRd2_innerSup_of_mem_unbddDualEvent2` in `BoundaryWitnesses.lean`). Regularizing onto operator-norm balls (`fRp2Ball`, `fRd2Ball`, `fRp3Ball`, `fRd3Ball`, `fRdLifted2AtRBall`, `fRpMultiBall`, `fRdMultiBall`, `fRdLiftedMultiAtRBall`) yields compact feasible sets and recovers the unconstrained primal upper bounds (`min_fRp2Ball_le_fRp2`, `min_fRp3Ball_le_fRp3`, `min_fRpMultiBall_le_fRpMulti`). Moreover, all ball-radius and convergence hypotheses required for the intermediate random-dual theorems (`phi0TwoBall`, `phi0ThreeBall`, `phi0MultiBall`, `phiBar0TwoScaledBall`, `phiBar0MultiScaledBall`) are eliminated in the final unconditional saddle-point injectivity theorems (`isTypicallyInjectiveByMode_two_of_rdtObjective2_pos`, `isTypicallyInjectiveByMode_three_of_rdtObjective3_pos`, `isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos`, `isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos`, `isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos`).

2. **Missing `1 / √n` scaling on `max(z, 0)ᵀ h^{(2)}` in `(eq:plta16)` (`injdeeprelunet.tex:2153`, compare `(eq:plhrd5)` at `injdeeprelunet.tex:2188`)**:
   Equation `(eq:plta16)` omits the `(√n)⁻¹` factor in front of `max(z, 0)ᵀ h^{(2)}` that is present in Theorem 1 (`(eq:ta16)`) and `(eq:plhrd5)`. Without `(√m₀)⁻¹`, the Gaussian variance of the dual linear functional exceeds `2(1 + ‖max(z, 0)‖₂² / n)` (`variance_phiRd2Unscaled_four_one_one`, `variance_phiRd2_four_one_one`, `variance_phiRd2Unscaled_ne_two_mul_primalVar` in `BoundaryWitnesses.lean`). `fRdLifted2AtR` and `fRdLifted2AtRBall` retain `phiRd2` with `(√m₀)⁻¹`, proving `integral_exp_neg_fRpLifted2AtRBall_le` and `isTypicallyInjectiveByMode_two_of_phiBar0_2ScaledBall_pos`.

3. **Shared first-layer active support (`S₁ = S₂`) and finite-`n` weak injectivity (`injdeeprelunet.tex:1099-1108`, `1206-1224`, `(eq:ex1a4a0a2)`–`(eq:ex1a4a0a3)`, Lemma 1 `lemma:lemma1`)**:
   When two distinct inputs share the same first-layer ReLU support (`S₁ = S₂`), the symmetric differences `S_{d₁}` and `S_{d₂}` are empty so `[M | -M]` has rank at most `n < 2n` (`n ≥ 1`) for every matrix `M`, unconditionally refuting `(eq:ex1a4a0a3)` (`rank_fromCols_neg_lt_two_mul` in `BoundaryWitnesses.lean`). In addition, `exists_same_layer1_support_card_gt_min` exhibits an explicit `(n, m₁, m₂) = (2, 2, 3)` witness (using a rank-1 `3 × 2` matrix `A₂` with `|S₀| = 3 < 2n = 4`) where `|S₀| > min(|S₁|, |S₂|)`. Moreover, in weak mode at fixed `n = 1` (`arch122 = ![1, 2, 2]`), on the positive-measure cone `weakInjCounterexampleCone` (`1 / 64 > 0`), Layer 1 is globally injective and `0 < fRp2 .weak (W 0) (W 1)` yet `xBar = ![1]` collides with a distinct input (`measureReal_weakInjCounterexampleCone_pos`, `injective_layer1_of_mem_weakInjCounterexampleCone`, `fRp2_weak_pos_of_mem_weakInjCounterexampleCone`, `exists_ne_and_reluNet_eq_of_mem_weakInjCounterexampleCone`). Instead, `ae_reluVec_injOn_biUnion_of_finrank_le` separates inputs directly on `V₁ ⊔ V₂` of dimension `≤ 2n`, and `measureReal_activeSupportCard_reluVec_mulVec_eq_le` shows the boundary event `{‖max(A u₀, 0)‖₀ = n}` vanishes as `n → ∞`, proving asymptotic typical weak injectivity (`isTypicallyInjectiveByMode_two_of_fRp2_pos`, `isTypicallyInjectiveByMode_succ_of_fRpMulti_pos`).

4. **Inner minimization printed as `\max` in `(eq:hrd9)`, `(eq:hrd11)`, `(eq:plhrd9)` (`injdeeprelunet.tex:1351-1356`, `1381-1383`, `2226-2231`)**:
   Although `(eq:hrd8)` minimizes over `z_i` and `t_i` and `(eq:hrd12)`, `(eq:plhrd12)`, `(eq:plhrd12a0)` compute the minimum, those displays print `\max_{z_i}` and `\max_{t_i}`, which are unbounded above (`not_bddAbove_fq1InnerObj_zero_one`, `not_bddAbove_fq2InnerObj_zero_one` in `BoundaryWitnesses.lean`). `sInf_fq1InnerObj_eq_fq1Bar` and `sInf_fq2InnerObj_eq_add_fq2Bar` (`SaddlePoint.lean`) formalize the inner optimizations as infima (`sInf`).

5. **Missing tail-probability factor in `(eq:hrd14)` (`injdeeprelunet.tex:1413`)**:
   For `g_i^{(1)} ≤ 0`, `(eq:hrd14)` omits the Gaussian tail factor `\frac{1}{2}(\mathrm{erf}(\bar{C}/\sqrt{2}) + 1)` multiplying `(g_i^{(1)})^2 / (4 \bar{\gamma}_1)` on `{h_i^{(2)} ≤ \bar{C}}`, causing the literal expression to diverge to `+∞` as `g_i^{(1)} → -∞` (`fq1HatNegPaper_ne_fq1HatNegCorrected_neg_one`, `tendsto_fq1HatNegPaper_atBot_atTop`, `integral_fq1Bar_one_zero_nonpos` in `SaddlePoint.lean`). `fq1HatNegCorrected` and `fq1_eq_add_setIntegral` include the Gaussian CDF factor.

6. **Missing square on `c₃` in `(eq:plhrd15a0)` and `c₂` subscript typo in `(eq:plhrd16a0)`–`(eq:plhrd17)` (`injdeeprelunet.tex:2312, 2347, 2388`)**:
   The stationary optimizer formula `\hat{\gamma}_{sph} = (c_3 + \sqrt{c_3 + 4}) / 4` omits the square on `c_3` under the radical (`gammaSphHatPaper_counterexample` in `SaddlePointLifted.lean`), and `(eq:plhrd16a0)`–`(eq:plhrd17)` print `c₂` in `\log(1 - c_2 / (2 \hat{\gamma}_{sph}))` in place of `c₃` from `(eq:plhrd16)`. `gammaSphHat c₃ = (c₃ + √(c₃² + 4)) / 4` satisfies `gammaSphHat_quad_eq_one` and uniquely maximizes `sphSaddleObj c₃` on `(c₃ / 2, ∞)` (`sSup_sphSaddleObj_eq`), and `plRdtKernel2` retains `c₃`.

7. **Subscript `\gamma` for `\gamma_2` in `(eq:3layhrd16)`–`(eq:3layhrd17)` (`injdeeprelunet.tex:1833`, `1907`)**:
   Both `(eq:3layhrd16)` and `(eq:3layhrd17)` print `-\gamma r_2^2 / r^2` instead of `-\gamma_2 r_2^2 / r^2` from `(eq:3layhrd7)` and `(eq:3layhrd19)` (`rdtKernel3_literalGamma_ne_rdtKernel3` in `BoundaryWitnesses.lean`). `rdtKernel3` and `integral_sInf_lagrangian1_3_eq_rdtKernel3` (`LagrangianDuality.lean`) retain `\gamma_2`, matching `rdtKernelMulti` at `d = 1` (`rdtKernelMulti_one_eq_rdtKernel3`).

8. **Signs and omitted variance-gap term in `(eq:pl3layhrd19)`–`(eq:pl3layhrd20)` (`injdeeprelunet.tex:2466-2471`, `2480-2485`)**:
   Equations `(eq:pl3layhrd19)` and `(eq:pl3layhrd20)` print `+ (\alpha_i^{(0)} / c_3) \log(f_{q,1}^{(lift,i)})` and `+ (\alpha_l^{(0)} / c_3) \log(f_{q,2}^{(lift,l)})` with `+` instead of `-` and omit the variance-gap term `\frac{c_3}{2}(1 + \sum_{i=1}^{l-1} (r_i^{(0)})^2)` from `(eq:plhrd16a0)` (`plRdtKernel2PaperMulti_lt_plRdtKernel2` in `BoundaryWitnesses.lean`). `plRdtKernelMulti` preserves the `-` signs and variance-gap term, matching `plRdtKernel2` at `d = 0` (`plRdtKernelMulti_zero_eq_plRdtKernel2`) and proving `isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos`.

## Module Map

All modules live under [Papers/arxiv_2412_19677/](Papers/arxiv_2412_19677/) (`Papers.arxiv_2412_19677.*`):
- `Defs.lean`: Core injectivity modes, proportional-growth regimes, `IsInjectivelyAdmissible`, `injectivityCapacity`, and primal/dual minimax functionals.
- `InjectivityAlgebra.lean`: Dual-solved Euclidean-norm forms, ball-to-unconstrained coercion, and deterministic primal minimax active-support bounds.
- `SubspaceInjectivity.lean`: Almost-sure subspace-union ReLU injectivity, weak-mode boundary probability decay, Lemma 1, Lemma 2, and inductive capacity transfer.
- `ContinuumGordon.lean`: Finite-net continuum Gordon expectation, lower-tail, Lipschitz concentration, and lifted exponential-moment comparisons.
- `GaussianCoordinates.lean`: Layerwise Gordon covariance algebra, flat Gaussian coordinate equivalences, and Gaussian operator-norm tail bounds.
- `RandomDuality2Layer.lean`: 2-layer compact domain setup, `O(1 / √n)` concentration, and Theorem 1 (`isTypicallyInjectiveByMode_two_of_phi0_2Ball_pos`).
- `RandomDuality3Layer.lean`: 3-layer compact domain setup, `O(1 / √n)` concentration, and Theorem 2 (`isTypicallyInjectiveByMode_three_of_phi0_3Ball_pos`).
- `SaddlePoint.lean`: Square-root variational trick, piecewise inner optimizers `fq1Bar` and `fq2Bar`, exact Gaussian expectations `fq1` and `fq2`, and `(eq:hrd14)` counterexamples.
- `SaddlePointLifted.lean`: Spherical MGF saddle-point calculus, closed-form Gaussian MGFs `fq2Lift` and `fq1Lift`, product Fubini factorization, midpoint secant grid helpers, and `(eq:plhrd15a0)` counterexample.
- `LagrangianDuality.lean`: Weak minimax duality, plain and partially lifted RDT saddle-point kernels/objectives (`rdtObjective2`, `rdtObjective3`, `rdtObjectiveMulti`, `plRdtObjective2`, `plRdtObjectiveMulti`), and 2-layer finite-`n` lifted dual lower bound.
- `LiftedRandomDuality.lean`: Radius grid perturbation, Theorem 3 (`isTypicallyInjectiveByMode_two_of_phiBar0_2ScaledBall_pos`), and unconditional 2-layer lifted saddle-point injectivity (`isTypicallyInjectiveByMode_two_of_plRdtObjective2_pos`).
- `SaddlePointBridge2Layer.lean`: `d = 0` specializations and unconditional 2-layer plain RDT injectivity bridge (`isTypicallyInjectiveByMode_two_of_rdtObjective2_pos`).
- `SaddlePointBridge3Layer.lean`: `d = 1` specialization and unconditional 3-layer plain RDT injectivity bridge (`isTypicallyInjectiveByMode_three_of_rdtObjective3_pos`).
- `MultiLayerCoords.lean`: General `(d + 2)`-layer Gaussian dual space, Euclidean-norm forms, ball coercion, and flat Gaussian coordinates.
- `MultiLayerRandomDuality.lean`: General `(d + 2)`-layer continuum Gordon comparison, Lipschitz concentration, and random dual injectivity (`isTypicallyInjectiveByMode_multi_of_phi0_MultiBall_pos`).
- `MultiLayerLiftedDuality.lean`: Multi-layer constant-radius slice lifted Gordon comparison and multi-radius grid bridge (`isTypicallyInjectiveByMode_multi_of_phiBar0_MultiScaledBall_pos`).
- `MultiLayerPlainBridge.lean`: Unconditional multi-layer plain RDT saddle-point injectivity (`isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos`).
- `MultiLayerLiftedBridge.lean`: Unconditional multi-layer partially lifted RDT dual feasibility and saddle-point injectivity (`isTypicallyInjectiveByMode_multi_of_plRdtObjectiveMulti_pos`).
- `LayerOneInjectivity.lean`: Constructive proof of typical global injectivity and admissibility of 1-layer Gaussian ReLU networks for `α₁ > 6 / (1 + fq2 1)`.
- `CapacityBounds.lean`: End-to-end `injectivityCapacity` upper bounds, admissible-prefix extension theorems, and constructive non-vacuity (`exists_isInjectivelyAdmissible`, `exists_capacity_upper_bound_two`, `exists_capacity_upper_bound_multi`).
- `BoundaryWitnesses.lean`: Genuine-carrier counterexamples and boundary witnesses documented under `## Formalization Notes`.
