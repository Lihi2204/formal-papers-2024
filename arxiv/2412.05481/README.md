# A Compositional Atlas for Algebraic Circuits (`arXiv:2412.05481`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 (`v4.36.0`) formalization of **Benjie Wang, Denis Deratani Mauá, Guy Van den Broeck, and YooJung Choi**, *"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`).

Every definition, algorithm, lemma, proposition, theorem, corollary, example, case study, and `#P`-hardness reduction in the paper (Theorems 1–10, Algorithms 1–5, Lemma 1, Proposition 1, Corollary 1, Appendix A Lemma and Corollary, Tables 1–3, Examples 1–4, Figures 1–3, and all 7 case studies) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2412_05481`, with zero `sorry`s, zero custom axioms, and zero megatheorem axioms. Seven subtle boundary hypotheses in the source preprint are documented with compiling standard-Lean-axioms counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Compositional Atlas for Algebraic Circuits*
- **Author(s)**: Benjie Wang, Denis Deratani Mauá, Guy Van den Broeck, YooJung Choi
- **Copyright**: Copyright © 2024 Benjie Wang, Denis Deratani Mauá, Guy Van den Broeck, YooJung Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05481 (`arXiv:2412.05481v2`); arXiv:2412.05481
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2412_05481` and are re-exported by the root entry module `Papers/arxiv_2412_05481.lean`:

| Module | Contents |
| :--- | :--- |
| `Semirings.lean` | Commutative semirings (`BoolSemiring`, `MaxTimesSemiring`), `supportMap`, `invMap`, `powMap`, variable assignments (`Assign`, `override`, `restrict`), functional operators (`aggFn`, `prodFn`, `mapFn`, `factorizedFn`), and `amcValue` / `twoAMCValue` |
| `Defs.lean` | `NodeKind`, `AlgCircuit` DAGs, `scope`, `vars`, `eval`, `evalRoot`, `numEdges`, `numNodes`, structural properties (`IsReachable`, `IsUnivariate`, `IsSmooth`, `IsDecomposable`, `IsXDeterministic`, `IsDeterministic`, `IsXCompatible`, `IsCompatible`, `IsStructuredDecomposable`, `IsXSupportCompatible`, `IsSupportCompatible`, `IsXFirst`), and `factorizedMul` |
| `BasicOps.lean` | Algorithm 1 (`aggCircuit`), Theorem 1 (`tractable_aggregation`), Algorithm 4 (`mapCircuit`), Theorem 4 (`tractable_mapping`), Corollary 1 (`support_mapping_tractable`), Proposition 1 (`isXCompatible_of_subset`), Examples 1–3, and counterexamples |
| `ProdCmpDef.lean` | Lemma 1 (`decomposability_of_product`), node space and transition API for Algorithm 2 (`prodCmpCircuit`) |
| `ProdCmp.lean` | Correctness, structural properties, quadratic edge bound, preservation `(5.6)`, Theorem 2 (`tractable_product_compatible`), `omni_compatible_factorized`, and boundary counterexample |
| `ProdScmpDef.lean` | `HasBoundedScopes`, node space and transition API for Algorithm 3 (`prodScmpCircuit`) |
| `ProdScmp.lean` | Correctness, structural properties, linear edge/node bounds, preservation `(5.10)`, Theorem 3 (`tractable_product_support_compatible`), and boundary counterexample |
| `Composition.lean` | Preservation laws `(5.1)`–`(5.11)` and `(5.7b)`/`(5.7c)`, Theorem 5 (`composability_conditions`, Table 1), and Example 4 (`example_counter_compatibility`) |
| `TwoAMC.lean` | AMC tractability (`amc_tractable`), Figure 1 circuit separations (`fig1a_not_xDet`, `fig1b_xDet_not_xFirst`), Algorithm 5 (`twoAMCCircuit`), Theorem 8 (`twoAMC_tractable`), and `τ(1) ≠ 1` counterexample |
| `Separation.lean` | HMM family (`hmmCircuit`), Appendix A Lemma (`xFirst_eval_eq_linear_comb_Y_nodes`) and Corollary (`xFirst_Y_nodes_span`), Theorem 9 (`exponential_separation`), and univariate counterexample |
| `CaseStudiesCausal.lean` | 2AMC and Causal Inference case studies: PASP Max-Credal, PASP Max-Entropy, MMAP, SDP (with unguarded-zero counterexample), Causal Backdoor (quadratic & linear), Causal Frontdoor (quadratic), and joint non-vacuity witness |
| `CaseStudies.lean` | MFE (`mfeOptCircuit`, `mfe_tractable`, Appendix B.3.1 counterexample), Reverse-MAP (`reverseMAP_tractable`), and Theorem 7 (`tractability_of_compositional_queries`, Table 2) |
| `BoolCircuitDAG.lean` | Concrete topologically ordered univariate `BoolGate` / `BoolCircuitDAG` carrier with standard binary encoding (`encBoolGate`) and bridge to `AlgCircuit` |
| `HardnessXFirstDef.lean` | `TwoAMCXFirstInstance`, `ValidTwoAMCXFirstInstance`, `xFirstDivMap`, uniform-stride `termBlock` gadget, and node-level invariant proofs |
| `HardnessXFirst.lean` | `#SAT ≤_m #DNF` (`sharpDNF_sharpPMetricHard`), polynomial-time `#DNF ≤_p 2AMC` reduction (`dnfToValidTwoAMCXFirst`, `dnfToValidTwoAMCXFirst_eval`, `ℝ≥0` bridge), Theorem 6 (`twoAMC_xFirst_sharpPMetricHard`), and non-vacuity witness |
| `HardnessXDetDef.lean` | Rational max-tropical semiring `MaxTropRat`, `xDetEqOneMap`, `TwoAMCXDetInstance`, `ValidTwoAMCXDetInstance`, parsimonious base-4 `#Positive-1-in-3-SAT_3 ≤_p #SubsetSum`, exact 2-to-1 `#SubsetSum ≤_m #PosNumberPartition`, and `sharpPosNumberPartition_sharpPMetricHard` |
| `HardnessXDet.lean` | `xnorGates` circuit family, polynomial-time `#PosNumberPartition ≤_p 2AMC` reduction (`partToValidTwoAMCXDet`, `partToValidTwoAMCXDet_eval`, `ℝ≥0` bridge), Theorem 10 (`twoAMC_xDet_sharpPMetricHard`), and non-vacuity witness |

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2412.05481`). Declarations below are rooted in `Papers.arxiv_2412_05481`.

### Definitions & Preliminary Objects

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Commutative Semiring (`main.tex:291-293`) | `Mathlib`'s `CommSemiring S`, plus `BoolSemiring`, `MaxTimesSemiring`, `ℝ≥0`, `MaxTropRat` |
| Definition 2: Algebraic Circuit (`main.tex:302-318`) | `NodeKind`, `AlgCircuit`, `AlgCircuit.scope`, `AlgCircuit.vars`, `AlgCircuit.eval`, `AlgCircuit.evalRoot`, `AlgCircuit.numEdges`, `AlgCircuit.numNodes`, `AlgCircuit.IsUnivariate` |
| Definition 3: Smoothness & Decomposability (`main.tex:389-391`) | `AlgCircuit.IsSmooth`, `AlgCircuit.IsDecomposable` |
| Definition 4: `X`-Support (`main.tex:397-403`) | `AlgCircuit.xSupport` |
| Definition 5: `X`-Determinism (`main.tex:406-410`) | `AlgCircuit.IsXDeterministic`, `AlgCircuit.IsDeterministic`, `AlgCircuit.IsNodeDeterministic` |
| Definition 6: Support Mapping (`main.tex:460-462`) | `supportMap`, `supportMap_zero`, `supportMap_of_ne_zero`, `supportMap_mul`, `supportMap_add` |
| Definition 7: `X`-Compatibility (`main.tex:493-496`) | `AlgCircuit.Splits`, `AlgCircuit.IsXCompatible`, `AlgCircuit.IsCompatible`, `AlgCircuit.IsStructuredDecomposable` (literal wording: `AlgCircuit.IsXCompatibleLiteral`) |
| Definition 8: `X`-Support Compatibility (`main.tex:515-518`) | `AlgCircuit.XSupportIso`, `AlgCircuit.IsXSupportCompatible`, `AlgCircuit.IsSupportCompatible` |
| Definition 9: `X`-Firstness (`main.tex:677-682`) | `AlgCircuit.IsXFirst` |
| Basic operators: Aggregation, Product, Mapping (`main.tex:429-465`) | `aggFn`, `prodFn`, `mapFn`, `factorizedFn`, `amcValue`, `twoAMCValue` |
| Transformation properties (`main.tex:535-549`) | `AlgCircuit.IsAdditive`, `AlgCircuit.IsMultiplicative`, `AlgCircuit.SatisfiesProdZeroOne`, `AlgCircuit.DistributesOverSums`, `AlgCircuit.DistributesOverProds` |

### Algorithms, Lemmas, Propositions, Corollaries & Theorems

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Algorithm 1: `AGG` (`main.tex:858-873`) | `AlgCircuit.aggCircuit` | Faithful |
| Theorem 1: Tractable Aggregation (`main.tex:483-485`) | `AlgCircuit.tractable_aggregation` | Faithful |
| Lemma 1: Decomposability of Product (`main.tex:987-989`) | `AlgCircuit.decomposability_of_product` | Faithful |
| Algorithm 2: `PROD-CMP` (`main.tex:876-896`) | `AlgCircuit.prodCmpCircuit` | Source note 1 (`IsUnivariate`) |
| Theorem 2: Tractable Product — Compatibility (`main.tex:502-504`) | `AlgCircuit.tractable_product_compatible` | Source notes 1, 3 |
| Proposition 1: Properties of `X`-Compatibility (`main.tex:509-511`) | `AlgCircuit.isXCompatible_of_subset` | Source note 2 (`IsXCompatible`) |
| Algorithm 3: `PROD-SCMP` (`main.tex:899-916`) | `AlgCircuit.prodScmpCircuit` | Faithful |
| Theorem 3: Tractable Product — Support Compatibility (`main.tex:529-531`) | `AlgCircuit.tractable_product_support_compatible` | Source note 3 |
| Algorithm 4: `MAPPING` (`main.tex:919-930`) | `AlgCircuit.mapCircuit` | Faithful |
| Theorem 4: Tractable Mapping (`main.tex:542-549`) | `AlgCircuit.tractable_mapping` | Faithful |
| Corollary 1: Support Mapping (`main.tex:556-558`) | `AlgCircuit.support_mapping_tractable` | Source note 4 (`NoZeroDivisors`) |
| Theorem 5 & Table 1: Composability Conditions (`main.tex:614-617`, `(5.1)`–`(5.11)`) | `AlgCircuit.composability_conditions` | Faithful (with notes 1–4) |
| Theorem 6: `#P`-Hardness of 2AMC with `X`-Firstness (`main.tex:689-691, 1209-1226`) | `twoAMC_xFirst_sharpPMetricHard`, `dnfToValidTwoAMCXFirst_eval`, `dnfToTwoAMCXFirst_eval_eq_nnreal`, `witness_twoAMC_xFirst_valid` | Faithful |
| Theorem 7 & Table 2: Tractability of Compositional Queries (`main.tex:659-661`) | `AlgCircuit.tractability_of_compositional_queries` | Faithful (with notes 6, 7) |
| Algorithm 5: 2AMC Algorithm (`main.tex:1368-1380`) | `AlgCircuit.twoAMCCircuit`, `AlgCircuit.twoAMCCircuit_correct` | Source note 5 (`τ 1 = 1` for literal Alg. 5) |
| Theorem 8: Tractability Conditions for 2AMC (`main.tex:694-696`) | `AlgCircuit.twoAMC_tractable` (handles all `τ` with `τ 0 = 0` in `≤ |C| + 2` edges) | Faithful (unconditional via `mapCircuitXFirst` + `scaleRootCircuit`) |
| Appendix A Lemma (`main.tex:1420-1425`) | `AlgCircuit.xFirst_eval_eq_linear_comb_Y_nodes` | Faithful |
| Appendix A Corollary (`main.tex:1457-1459`) | `AlgCircuit.xFirst_Y_nodes_span` | Faithful |
| Theorem 9: Exponential Separation (`main.tex:779-781`) | `AlgCircuit.exponential_separation`, `AlgCircuit.hmmCircuit_properties` | Source note 1 (`IsUnivariate`) |
| Theorem 10: `#P`-Hardness of 2AMC with `X`-Determinism (`main.tex:1483-1496`) | `twoAMC_xDet_sharpPMetricHard`, `partToValidTwoAMCXDet_eval`, `partToTwoAMCXDet_eval_eq_nnreal`, `witness_twoAMC_xDet_valid` | Faithful |

### Examples, Figures & Case Studies

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Example 1: Marginal MAP (`main.tex:467-472`) | `AlgCircuit.example_mmap_decomposition` |
| Example 2: Partition Function and MAP (`main.tex:569-573`) | `AlgCircuit.example_partition_and_map` |
| Example 3: Power Function in Probability Semiring (`main.tex:576-577`) | `AlgCircuit.example_power_function` |
| Example 4: Counterexample to `(5.6)` for Compatibility (`main.tex:1168-1170`) | `AlgCircuit.example_counter_compatibility` |
| Figure 1a / 1b: `X`-Determinism vs `X`-Firstness (`main.tex:321-380`) | `AlgCircuit.fig1a_not_xDet`, `AlgCircuit.fig1b_xDet_not_xFirst` |
| AMC tractability (`main.tex:663-675`) | `AlgCircuit.amc_tractable` |
| Case Study: MMAP (`main.tex:1538-1550`) | `AlgCircuit.mmap_tractable` |
| Case Study: PASP Max-Credal & Max-Entropy (`main.tex:1551-1574`) | `AlgCircuit.pasp_maxCredal_tractable`, `AlgCircuit.pasp_maxEnt_tractable` |
| Case Study: Same-Decision Probability (`main.tex:1575-1600`) | `AlgCircuit.sdp_tractable`, `AlgCircuit.sdpMap` (see note 6) |
| Case Study: Causal Backdoor — quadratic & linear (`main.tex:792-794, 1608-1633`) | `AlgCircuit.causal_backdoor_quadratic`, `AlgCircuit.causal_backdoor_linear`, `AlgCircuit.witness_causal_joint_hypotheses` |
| Case Study: Causal Frontdoor — quadratic (`main.tex:795-797, 1634-1652`) | `AlgCircuit.causal_frontdoor_quadratic` |
| Case Study: Most Frugal Explanation (`main.tex:1658-1688`) | `AlgCircuit.mfe_tractable`, `AlgCircuit.mfeOptCircuit` (see note 7) |
| Case Study: Reverse MAP (`main.tex:1689-1699`) | `AlgCircuit.reverseMAP_tractable` |

## Upstream Dependencies Reused

- **Mathlib**: `CommSemiring`, `NNReal` (`ℝ≥0`), `Rat` (`ℚ`), `Finset`, `Fintype`, `Submodule`, `Module.finrank` (for the linear-algebraic rank argument in Theorem 9), `List`, `Equiv`.
- **Cslib / CslibFrontier**:
  - `Cslib.Complexity.SharpPMetricHard`, `MetricReducible`, `ParsimoniousReducible`, `SharpPHard`
  - `Cslib.Complexity.SharpSAT_sharpPComplete`, `Cslib.Complexity.SharpDNF`, `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.DNF`, `KarpLubyMadras.computableInPolyTime_consistent` (Theorem 6)
  - `Cslib.Complexity.SharpThreeSAT_sharpPComplete`, `parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree`, `PositiveOneInExactThreeSATThree`, `ThreeSAT.covers`, `SubsetSumInstance`, `SubsetSum.toPartition`, `SubsetSum.computableInPolyTime_toPartition`, `Nat.sum_range_mul_pow_inj` (Theorem 10)
  - `Turing.MultiTapeTM.ComputableInPolyTime` and its polynomial-time encoding combinators (`encPair`, `encSum`, `encList`, `encNat`, `encUnary`, `encBool`, `encCNF`, `encDNF`).

## Formalization Notes

During formalization of `arXiv:2412.05481`, seven subtle boundary assumptions and proof-step details were identified where the literal wording in `main.tex` admits a counterexample unless clarified. For each item below, we provide both a compiling counterexample theorem under standard Lean axioms and a faithful sharp repair proving the intended theorem in full:

1. **Univariate inputs (`IsUnivariate`) in Algorithm 2 (`PROD-CMP`) and Theorem 9 (`main.tex:502-504, 779-781, 876-896`)**:
   - Definition 2 (`main.tex:305`) allows multivariate input nodes (`scope(l) ⊆ V`), whereas Algorithm 2 (`main.tex:884`) assumes input nodes on overlapping scopes share identical single-variable scope, and Theorem 9 (`main.tex:779-781`) fails if multivariate input nodes are allowed since a single multivariate input leaf computes `p_n(X, Y)` with 1 node (`0` edges) and is vacuously `X`-first.
   - **Witness**: `AlgCircuit.counterexample_thm9_without_univariate` (`Separation.lean`) constructs a 1-node smooth, decomposable, deterministic, `X`-first multivariate circuit realizing the HMM distribution `p_n` for every `n`.
   - **Repair**: Adding `IsUnivariate` (standard in circuit compilation, where every input leaf has `|scope(l)| ≤ 1`) makes both Algorithm 2 (`AlgCircuit.tractable_product_compatible`) and Theorem 9 (`AlgCircuit.exponential_separation`, with lower bound `2^n`) hold unconditionally.

2. **Scope-splitting `X`-compatibility in Definition 7 and Proposition 1 (`main.tex:493-496, 509-511`)**:
   - The literal wording of Definition 7 (`AlgCircuit.IsXCompatibleLiteral`, `main.tex:493-496`) requires matching decompositions for every pair of product nodes whose scopes have equal nonempty intersection with `X`, without requiring those product nodes to actually split `X`. Under this literal phrasing, Proposition 1 (`X`-compatibility implies `X'`-compatibility for `X' ⊆ X`) fails when a product node has a dummy sub-circuit outside `X` and `X'` is strictly smaller than `X`.
   - **Witness**: `AlgCircuit.counterexample_prop1_literal` (`BasicOps.lean`).
   - **Repair**: Formalizing `X`-compatibility via `AlgCircuit.Splits` (`AlgCircuit.IsXCompatible`), which checks product pairs that both split `X` (`scope(α_1) ∩ X ≠ ∅` and `scope(α_2) ∩ X ≠ ∅`), makes Proposition 1 (`AlgCircuit.isXCompatible_of_subset`) hold unconditionally while remaining strictly compatible with all of Theorems 2, 3, 5, and 7.

3. **Output compatibility scope when `vars(C) ≠ vars(C')` in Theorems 2 and 3 (`main.tex:502-504, 529-531`)**:
   - When multiplying two circuits `C(V)` and `C'(V')` with distinct variable sets `V ≠ V'`, the output circuit `PROD-CMP(C, C')` or `PROD-SCMP(C, C')` is guaranteed to be `(V ∩ V')`-compatible (resp. `(V ∩ V')`-support-compatible) with `C` and `C'`.
   - **Witnesses**: For Theorem 3 (`PROD-SCMP`), `AlgCircuit.counterexample_thm3_vars_ne` (`ProdScmp.lean`) witnesses the disjoint-variable obstruction where `P` over `{0, 1}` cannot be `V`-support-compatible with `C` over `{0}` (only `(V ∩ V')`-support-compatible). For Theorem 2 (`PROD-CMP`), `AlgCircuit.counterexample_thm2_literal_vars_ne` (`ProdCmp.lean`) constructs a case with `V = {1, 2} ⊆ V' = {1, 2, 3}` that refutes `IsXCompatibleLiteral` (the literal Definition 7 wording addressed in Note 2) rather than `IsXCompatible`.
   - **Repair**: Theorems 2 (`AlgCircuit.tractable_product_compatible`) and 3 (`AlgCircuit.tractable_product_support_compatible`) state the sharp `(V ∩ V')` output compatibility (which coincides with `V = V'` whenever the two circuits share the same scope, as in all applications in Table 1 and Section 4).

4. **No zero divisors in Corollary 1 (`cor:support_mapping`, `main.tex:556-558`)**:
   - Corollary 1 asserts that the support mapping `⟦·⟧_{S → S'}` satisfies `(Multiplicative)` for every commutative semiring `S`, which requires `a ≠ 0 ∧ b ≠ 0 → a * b ≠ 0` (i.e., `[NoZeroDivisors S]`). Over `ℕ × ℕ` (which is zero-sum-free and has zero divisors), `(1, 0) * (0, 1) = (0, 0)`, so `supportMap ((1, 0) * (0, 1)) = 0 ≠ 1 = supportMap (1, 0) * supportMap (0, 1)` into `BoolSemiring`, refuting both branch (i) and branch (ii) of literal Corollary 1.
   - **Witness**: `AlgCircuit.counterexample_cor1_zero_divisors` (`BasicOps.lean`, over `ℕ × ℕ`).
   - **Repair**: Adding `[NoZeroDivisors S]` yields `AlgCircuit.support_mapping_tractable` (and holds automatically for `BoolSemiring`, `ℕ`, `ℝ≥0`, `MaxTimesSemiring`, and `MaxTropRat`).

5. **Handling `τ(1) ≠ 1` in Algorithm 5 vs. Theorem 8 (`main.tex:694-696, 1368-1380`)**:
   - Theorem 8 (`main.tex:694-696`) assumes only `τ(0) = 0`, whereas Step 4 of literal Algorithm 5 (`MAPPING(·; τ)`) applies `τ` uniformly to every leaf of the post-aggregation circuit `C₃`, including `X`-only input leaves whose values lie in `{0, 1}`. At a product `X_0 ∧ Y_1` with `τ(a) = 2a` (`τ 0 = 0`, `τ 1 = 2 ≠ 1`), literal Algorithm 5 computes `τ(1) * τ(1) = 4` instead of `τ(1 * 1) = 2`.
   - **Witness**: `AlgCircuit.counterexample_alg5_tau_one` (`TwoAMC.lean`).
   - **Repair**: `AlgCircuit.twoAMCCircuit_correct` proves literal Algorithm 5 under `τ 0 = 0 ∧ τ 1 = 1`, while `AlgCircuit.twoAMC_tractable` proves Theorem 8 **unconditionally** for every `τ` with `τ 0 = 0` in `≤ |C| + 2` edges using `AlgCircuit.mapCircuitXFirst` (mapping `X`-only inputs via `supportMap` and `Y`-bearing inputs via `τ`) together with `AlgCircuit.scaleRootCircuit` for the degenerate `Y = ∅` case.

6. **Zero-denominator guard in the Same-Decision Probability (SDP) mapping (`appx:sdp`, `main.tex:1585`)**:
   - Appendix B.1.3 defines the 2AMC transformation `τ(a, b) = ⟦a ≥ b · T⟧`, which evaluates to `1` at `(0, 0)` (`0 ≥ 0 · T`) and therefore violates the Theorem 8 precondition `τ(0) = 0`.
   - **Witness**: `AlgCircuit.counterexample_sdp_unguarded_zero` (`CaseStudiesCausal.lean`).
   - **Repair**: Guarding the positivity of the denominator via `AlgCircuit.sdpMap T (a, b) = ⟦0 < b ∧ b * T ≤ a⟧` satisfies `τ(0, 0) = 0` and agrees with `a / b ≥ T` on all positive-probability events (`b > 0`), yielding `AlgCircuit.sdp_tractable` in linear time.

7. **Linear-time Most Frugal Explanation (MFE) construction (`appx:mfe`, `main.tex:1668-1684`)**:
   - Appendix B.3.1 proposes extracting optimal MFE assignments by applying `MAPPING(·; 𝟙_{a=1})` to `PROD-SCMP(τ_{-1}(AGG(C; H)), C)`. However, `𝟙_{a=1}` is neither `(Multiplicative)` nor `(Additive)` (for instance, `1/2 * 2 = 1` maps to `1` while `𝟙_{1/2=1} * 𝟙_{2=1} = 0`), so `MAPPING(·; 𝟙_{a=1})` does not commute with product nodes and produces an incorrect circuit.
   - **Witness**: `AlgCircuit.counterexample_mfe_mapping_step` (`CaseStudies.lean`).
   - **Repair**: The Table 2 linear-time MFE tractability claim (`O(|C|)`) is nevertheless completely true (and in fact holds using only `H`-determinism and `I⁻`-determinism, without requiring `(H ∪ I⁻)`-determinism): `AlgCircuit.mfeOptCircuit` (`CaseStudies.lean`) constructs the pruned optimal-branch circuit directly from the bottom-up max-times values `mfeNodeMax` in `≤ |C|` edges (`AlgCircuit.mfe_tractable`), establishing and strictly generalizing the MFE row of Theorem 7 / Table 2.

- **Note on `main.tex:1225` (Proof of Theorem 6)**: In the parenthetical equality on `main.tex:1225`, the paper writes `∑_y φ'(x, y) = max_y φ(x, y) ≤ 1` for a fixed assignment `x`. In fact, each consistent DNF term `t_i` satisfied by `x` contributes its own unique `y`-encoding to the sum, so `∑_y φ'(x, y)` equals the count `k(x) ≥ 0` of consistent terms satisfied by `x` (which can exceed `1`). This is precisely why the paper's inner weight pair `(1, 1)` on `Y_l = ⊤` (producing `(k(x), k(x))` in `ℕ × ℕ` / `ℝ≥0 × ℝ≥0`) and division mapping `τ(a, b) = a / b` (`k(x) / k(x) = 1` for `k(x) > 0`, `0 / 0 = 0` for `k(x) = 0`, `main.tex:1218-1224`) work cleanly. Theorem 6 and its reduction construction hold without modification (`dnfToValidTwoAMCXFirst_eval`, `twoAMC_xFirst_sharpPMetricHard`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2412_05481
lake exe axioms --module Papers.arxiv_2412_05481
lake exe runLinter --no-build
```
