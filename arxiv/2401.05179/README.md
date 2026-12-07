# Intertwining Curvature Bounds for Graphs and Quantum Markov Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Intertwining Curvature Bounds for Graphs and Quantum Markov Semigroups*
- **Authors**: Florentin Münch, Melchior Wirth, and Haonan Zhang
- **Copyright**: Original paper copyright (c) 2024 Florentin Münch, Melchior Wirth, and Haonan Zhang.
- **Source**: [arXiv:2401.05179v1](https://arxiv.org/abs/2401.05179) (2024), compiled LaTeX source `Draft_2024_01_09_f.tex`.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) — full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind, in accordance with Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2401_05179.lean`, `Papers/arxiv_2401_05179/**/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2401.05179v1` into Lean 4.
- **Non-endorsement**: No endorsement of this adaptation by the original authors is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
worked examples proved in Sections 1–3 (§2.1–§2.2, §3.1–§3.3) of `arXiv:2401.05179v1`
(`Draft_2024_01_09_f.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All declarations live in `namespace Papers.arxiv_2401_05179` (subdivided into
`WeightedGraphCurvature` for Section 2 and `QuantumMarkovSemigroup` for Section 3). Standard
conventions and totalizations — namely representing the removable $0/0$ logarithmic-mean ratio at
$\beta = 1 - 2\lambda$ in the two-point example via `Real.logMean`, enforcing the standing
irreflexivity convention $b(x, x) = 0$ (`Draft_2024_01_09_f.tex:228`) together with the
non-degeneracy hypothesis `2 ≤ Fintype.card X` for complete-graph optimality, and working over
arbitrary finite index types `ι` (`[Fintype ι] [DecidableEq ι]`) for $M_n(\mathbb{C})$ — are
incorporated directly into the definitions and theorem statements. External literature results
recalled in prose or remarks for context — namely Alicki's forward decomposition theorem (`[Ali76]`),
Maas's two-point entropic curvature formula (`[Maa11]`), Münch's MLSI decay remark (`[Mun23b]`), the
three-point entropic-curvature divergence remark (`[KLMP23]`), and the concluding remark on Umegaki
relative-entropy / MLSI decay from `[CM20a, Section 11]` — are cited literature context rather
than re-proved theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
| :--- | :--- | :--- |
| Re-export entrypoint | [`Papers/arxiv_2401_05179.lean`](Papers/arxiv_2401_05179/) | Exports all 18 modules |
| §2 Setup: weighted graphs, Laplacian & gradient | [`Graph/Basic.lean`](Papers/arxiv_2401_05179/Graph/Basic.lean) | `FiniteWeightedGraph`, `VertexL2`, `EdgeL2`, `laplacian`, `heatSemigroup`, `carreDuChampDiag`, `carreDuChamp₂`, `grad`, `laplacian_eq_grad_adjoint_comp_grad` |
| §2 Gradient estimates, intertwining curvature & 2-/3-point examples | [`Graph/Intertwining.lean`](Papers/arxiv_2401_05179/Graph/Intertwining.lean) | `SatisfiesGradEst`, `satisfiesGradEst_affine_iff_bakryEmery`, `bakryEmery_semigroup_iff_gamma2`, `HasIntertwiningCurvature`, `HasIntertwiningCurvature.bakryEmery`, `twoPointGraph_bakryEmery`, `twoPointGraph_maas_bound`, `threePointGraph_bakryEmery` |
| §2 Main theorem, $\vec{\Gamma}_2$ criterion & complete graphs | [`Graph/Bounds.lean`](Papers/arxiv_2401_05179/Graph/Bounds.lean) | `HasIntertwiningCurvature.satisfiesGradEst`, `hasIntertwiningCurvature_iff_exists_vecLaplacian`, `completeWeightedGraph`, `uniformCompleteWeightedGraph_hasIntertwiningCurvature` ($1/2 + 1/n$), `completeWeightedGraph_intertwiningCurvature_le` |
| §2.1 Universal curvature lower bounds | [`Graph/UniversalBounds.lean`](Papers/arxiv_2401_05179/Graph/UniversalBounds.lean) | `idleHodgeLaplacian`, `universal_bound_intertwining` ($-3/2 - 1/P_{\min}$), `HasIntertwiningCurvature.mono`, `connected_universal_bound_intertwining` ($-2/P_{\min}$), `universal_bound_bakryEmery` ($-1$), `universal_bound_bakryEmery_gradEst` |
| §2.2 Mapping representations | [`Graph/MappingRep.lean`](Papers/arxiv_2401_05179/Graph/MappingRep.lean) | `MappingRepresentation`, `MappingL2`, `mapGrad`, `edgeToMap`, `edgeToMap_isometry`, `laplacian_eq_sum_dirGradOp_adjoint_comp`, `satisfiesGradEst_iff_dirGradOp` |
| §2.2 Curvature via mapping representations | [`Graph/MappingRepBounds.lean`](Papers/arxiv_2401_05179/Graph/MappingRepBounds.lean) | `hasIntertwiningCurvature_iff_mappingRep`, `hasIntertwiningCurvature_zero`, `hasIntertwiningCurvature_of_comm_of_invol`, `hasIntertwiningCurvature_two_mul_min`, `hypercubeGraph_hasIntertwiningCurvature` |
| §3 Matrix traces, GNS inner product & complete positivity | [`QMS/Basic.lean`](Papers/arxiv_2401_05179/QMS/Basic.lean) | `normTrace`, `gnsInner`, `gnsInner_conj_symm`, `IsCompletelyPositive` |
| §3 Matrix powers, QMS generators & $\Gamma / \Gamma_2$ | [`QMS/Semigroup.lean`](Papers/arxiv_2401_05179/QMS/Semigroup.lean) | `matrixCpow`, `modularPower`, `IsQMSGenerator`, `IsGNSSymmetric`, `semigroupExp`, `carreDuChamp`, `iteratedCarreDuChamp` |
| §3 Hilbert $C^*$-bimodules & twisted modular group | [`QMS/FODC.lean`](Papers/arxiv_2401_05179/QMS/FODC.lean) | `HilbertCStarBimodule`, `GNSBimodule`, `FirstOrderDiffCalc`, `analyticExtension`, `twistedV`, `weightedInner`, `weightedNormSq` |
| §3 Existence & uniqueness of FODC | [`QMS/FODCProp.lean`](Papers/arxiv_2401_05179/QMS/FODCProp.lean) | `exists_firstOrderDiffCalc`, `fodcIso`, `existsUnique_fodc_iso` (`prop:fodc`) |
| §3 Alicki generators | [`QMS/AlickiGenerator.lean`](Papers/arxiv_2401_05179/QMS/AlickiGenerator.lean) | `alickiGenerator`, `alickiGenerator_eq_alicki_form`, `alickiGenerator_zero_eq_selfAdjoint_form`, `alickiGenerator_isQMSGenerator`, `alickiGenerator_isGNSSymmetric` |
| §3 Bimodule representation & Alicki calculus | [`QMS/AlickiFODC.lean`](Papers/arxiv_2401_05179/QMS/AlickiFODC.lean) | `AlickiTuple`, `HilbertCStarBimodule.exists_bimoduleEquiv_alickiTuple`, `alickiInvOfOrth`, `alicki_omega_neg_of_mod`, `alickiSubFODC`, `alickiFullFODC`, `alickiFullFODC_of_alicki` (`lem:Alicki_fodc`, part 1) |
| §3 Weighted gradient norms in Alicki calculus | [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean) | `HilbertSchmidt`, `hsMulLeft`, `hsMulRight`, `alicki_weightedNormSq_eq_symm_arg`, `alicki_weightedNormSq_eq`, `alicki_weightedNormSq_eq_symm_arg_of_fodc`, `alicki_weightedNormSq_eq_of_fodc`, `alicki_weightedNormSq_eq_of_alicki`, `alicki_weightedNormSq_nonvacuous`, `alicki_J_sign_counterexample`, `alicki_weightedNormSq_nonsymmetric_counterexample` (`lem:Alicki_fodc`, part 2) |
| §3 QMS intertwining curvature & $\vec{\Gamma}_2$ criterion | [`QMS/IntertwiningCriterion.lean`](Papers/arxiv_2401_05179/QMS/IntertwiningCriterion.lean) | `SatisfiesGradEst`, `SatisfiesGradEstAll`, `HasIntertwiningCurvature`, `HasIntertwiningCurvature.bakryEmery`, `hasIntertwiningCurvature_iff_exists_vecGenerator` |
| §3 Universal gradient estimates $\mathrm{GE}_\Lambda(K, \infty)$ for QMS | [`QMS/Intertwining.lean`](Papers/arxiv_2401_05179/QMS/Intertwining.lean) | `HasIntertwiningCurvature.satisfiesGradEstAll`, `HasIntertwiningCurvature.satisfiesGradEst`, `hasIntertwiningCurvature_neg_time_counterexample` |
| §3.1 Generalized dephasing & depolarizing sharpness | [`QMS/Dephasing.lean`](Papers/arxiv_2401_05179/QMS/Dephasing.lean) | `IsConditionalExpectation`, `pimsnerPopaIndex`, `dephasingGenerator`, `IsConditionalExpectation.hasIntertwiningCurvature_dephasing`, `depolarizingExpectation`, `pimsnerPopaIndex_depolarizingExpectation`, `hasIntertwiningCurvature_depolarizing`, `depolarizing_gamma2_sharp`, `depolarizing_intertwiningCurvature_sharp` |
| §3.2 Commuting jump operators & projections | [`QMS/CommutingJumps.lean`](Papers/arxiv_2401_05179/QMS/CommutingJumps.lean) | `alicki_set_eq_counterexample`, `alickiInvOfRangeEq`, `alickiGenerator_comp_commute`, `sum_alickiGenerator_hasIntertwiningCurvature`, `sum_alickiGenerator_hasIntertwiningCurvature_of_range_eq`, `commutingProjections_hasIntertwiningCurvature`, `projCondExp_isConditionalExpectation`, `projCondExp_pimsnerPopa_nonoptimal`, `commutingProjections_and_veryCommuting_nonvacuous` |
| §3.3 Sharp gradient estimate for the depolarizing semigroup | [`QMS/Depolarizing.lean`](Papers/arxiv_2401_05179/QMS/Depolarizing.lean) | `depolarizingGenerator`, `depolarizingFODC`, `weightedInner_depolarizingFODC_eq_operatorMean_symm`, `depolarizing_orthogonality_diag_offDiag`, `depolarizing_satisfiesGradEst` ($1/2 + 1/n$), `depolarizing_satisfiesGradEstAll_of_symm`, `depolarizing_not_satisfiesGradEstAll_leftTrivial` |

## Formalization Notes

All line references below refer to the compiled LaTeX source `Draft_2024_01_09_f.tex` of
`arXiv:2401.05179v1`. Where a statement or proof step in the source requires a repair or
disambiguation under the standing hypotheses, we record the corresponding Lean counterexample
(where applicable) together with the repaired statement and downstream proofs, all proved under
standard Lean axioms:

1. **Commutation notation $\vec{L}\mathcal{J} = \mathcal{J}\vec{L}$ (`Draft_2024_01_09_f.tex:408` and `742`, `arXiv:2401.05179v1`; [`Graph/Bounds.lean`](Papers/arxiv_2401_05179/Graph/Bounds.lean), [`Graph/MappingRepBounds.lean`](Papers/arxiv_2401_05179/Graph/MappingRepBounds.lean))**:
   - In `prop:Gamma_2_intertwining` (`Draft_2024_01_09_f.tex:408`) and `prop:gamma2 condition for intertwining` (`Draft_2024_01_09_f.tex:742`), the commutation relation is printed as $\vec{L}\mathcal{J} = \mathcal{J} L$ with a scalar $L$ on the right; the formalization uses the edge-field operator $\vec{L}\mathcal{J} = \mathcal{J}\vec{L}$, matching lines 419, 516, 760, and 823.

2. **Off-diagonal edge-weight identity in mapping representations (`Draft_2024_01_09_f.tex:684`, `arXiv:2401.05179v1`; [`Graph/MappingRep.lean`](Papers/arxiv_2401_05179/Graph/MappingRep.lean))**:
   - The identity $b(x, y) = \sum_{\delta(x) = y} c(x, \delta) m(x)$ is stated for all $x, y$, whereas $b(x, x) = 0$ and $f(x) - f(\delta(x)) = 0$ whenever $\delta(x) = x$. Property (a) determines this identity for $x \ne y$, which suffices unconditionally for `edgeToMap_isometry` and every part of `lem:tangent_space_mapping_rep` on `MappingL2`.

3. **Orthogonal-complement shift constant in the mapping-representation converse (`Draft_2024_01_09_f.tex:760`, `arXiv:2401.05179v1`; [`Graph/MappingRepBounds.lean`](Papers/arxiv_2401_05179/Graph/MappingRepBounds.lean))**:
   - In the converse direction of `prop:gamma2 condition for intertwining`, the shift $K(1 - VV^*)$ on $(\mathrm{ran}\, V)^\perp$ does not dominate $-L\vec{\Gamma}(\xi)/2$ when $L\vec{\Gamma}(\xi) > 0$; it is repaired to $(K + D/2)(1 - VV^*)$ in `hasIntertwiningCurvature_iff_mappingRep`.

4. **Second term of the quantum carré du champ (`Draft_2024_01_09_f.tex:903`, `arXiv:2401.05179v1`; [`QMS/Semigroup.lean`](Papers/arxiv_2401_05179/QMS/Semigroup.lean))**:
   - The displayed definition of $\Gamma(A, B)$ prints $\mathcal{L}(A)$ in place of $\mathcal{L}(B)$ in its second term; `carreDuChamp` uses $A^\ast \mathcal{L}(B)$, matching `Draft_2024_01_09_f.tex:1150`.

5. **Sign of the bimodule conjugation $\mathcal{J}$ in `lem:Alicki_fodc` (`Draft_2024_01_09_f.tex:1023`, `arXiv:2401.05179v1`; [`QMS/AlickiFODC.lean`](Papers/arxiv_2401_05179/QMS/AlickiFODC.lean), [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean))**:
   - The lemma writes $(\mathcal{J}\xi)_j = \sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$ without a minus sign. Because $\partial(A)_j = e^{-\omega_j/4}[v_j, A]$ satisfies $[v_j, A]^* = -[v_{j^*}, A^*]$, the unsigned formula satisfies $\partial(\sigma^{1/2}A^*\sigma^{-1/2}) = -\mathcal{J}\partial(A)$ rather than $\partial(\sigma^{1/2}A^*\sigma^{-1/2}) = \mathcal{J}\partial(A)$.
   - **Counterexample**: `Papers.arxiv_2401_05179.QuantumMarkovSemigroup.alicki_J_sign_counterexample` in [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean) exhibits an explicit $M_2(\mathbb{C})$ witness ($d = 2$, $\sigma = I_2$, $v = (E_{01}, E_{10})$, $\mathrm{inv} = \mathrm{swap}(0, 1)$, $\omega = 0$, $A = E_{00}$).
   - **Repaired formalization**: `alickiJ` defines $(\mathcal{J}\xi)_j = -\sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$, under which `alickiPartial_J`, `alickiSubFODC`, `alickiFullFODC`, and `alickiFullFODC_of_alicki` in [`QMS/AlickiFODC.lean`](Papers/arxiv_2401_05179/QMS/AlickiFODC.lean) satisfy all axioms of `FirstOrderDiffCalc`.

6. **Argument order of the operator mean $\Lambda$ in `lem:Alicki_fodc` and Section 3.3 (`Draft_2024_01_09_f.tex:1027` vs. proof `1041`, and `Draft_2024_01_09_f.tex:1402`, `arXiv:2401.05179v1`; [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean), [`QMS/Depolarizing.lean`](Papers/arxiv_2401_05179/QMS/Depolarizing.lean))**:
   - With $\Lambda(s, t) = s f(t/s)$, the calculation in the proof (`Draft_2024_01_09_f.tex:1041`) yields $\|\partial A\|_{\Lambda, \rho}^2 = \sum_{j=1}^d \tau\bigl([v_j, A]^* \Lambda(e^{-\omega_j/2} R(\rho), e^{\omega_j/2} L(\rho))[v_j, A]\bigr)$ (matching $f(L(\rho)R(\rho)^{-1})R(\rho) = \Lambda(R(\rho), L(\rho))$ at `Draft_2024_01_09_f.tex:1402`), whereas the displayed formulas at `Draft_2024_01_09_f.tex:1027` and `1402` print the arguments in the reversed order $\Lambda(e^{\omega_j/2} L(\rho), e^{-\omega_j/2} R(\rho))$ and $\Lambda(L(\rho), R(\rho))$. Both orders agree whenever $\Lambda$ is symmetric or $A$ is Hermitian, but can differ when $\Lambda$ is asymmetric and $A$ is not Hermitian.
   - **Counterexample**: `Papers.arxiv_2401_05179.QuantumMarkovSemigroup.alicki_weightedNormSq_nonsymmetric_counterexample` in [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean) ($M_2(\mathbb{C})$ with $\sigma = I_2$, $v_0 = \mathrm{diag}(1, -1)$, $\omega_0 = 0$, $\Lambda(s, t) = s$, $\rho = \mathrm{diag}(1, 2)$, $A = E_{01}$, where $\|\partial A\|_{\Lambda,\rho}^2 = 4$ while the reversed-argument expression evaluates to $2$; additionally `depolarizing_not_satisfiesGradEstAll_leftTrivial` in [`QMS/Depolarizing.lean`](Papers/arxiv_2401_05179/QMS/Depolarizing.lean) formalizes the paper's own remark at `Draft_2024_01_09_f.tex:1625`).
   - **Repaired formalization**: `alicki_weightedNormSq_eq_symm_arg` and `alicki_weightedNormSq_eq_symm_arg_of_fodc` in [`QMS/AlickiWeighted.lean`](Papers/arxiv_2401_05179/QMS/AlickiWeighted.lean) prove the unconditional identity with $\Lambda(e^{-\omega_j/2} R(\rho), e^{\omega_j/2} L(\rho))$, while `alicki_weightedNormSq_eq`, `alicki_weightedNormSq_eq_of_fodc`, and `alicki_weightedNormSq_eq_of_alicki` prove the printed order when $\Lambda$ is symmetric or $A$ is Hermitian (and analogously `weightedInner_depolarizingFODC_eq_operatorMean_symm`, `weightedInner_depolarizingFODC_eq_operatorMean`, and `weightedInner_depolarizingFODC_partialMap_eq_operatorMean` in [`QMS/Depolarizing.lean`](Papers/arxiv_2401_05179/QMS/Depolarizing.lean)).

7. **Nonnegative time domain $t \ge 0$ in the semigroup intertwining condition (`Draft_2024_01_09_f.tex:1073`, `arXiv:2401.05179v1`; [`QMS/IntertwiningCriterion.lean`](Papers/arxiv_2401_05179/QMS/IntertwiningCriterion.lean), [`QMS/Intertwining.lean`](Papers/arxiv_2401_05179/QMS/Intertwining.lean))**:
   - Condition (d) of the QMS intertwining curvature definition omits the restriction $t \ge 0$ in $(\vec{P}_t\xi \mid \vec{P}_t\xi) \le e^{-2Kt} P_t(\xi \mid \xi)$, whereas $P_t = e^{-t\mathcal{L}}$ is only a contraction semigroup for $t \ge 0$.
   - **Counterexample**: `Papers.arxiv_2401_05179.QuantumMarkovSemigroup.hasIntertwiningCurvature_neg_time_counterexample` in [`QMS/Intertwining.lean`](Papers/arxiv_2401_05179/QMS/Intertwining.lean) shows that the inequality fails at $t = -1 < 0$ for every $K < 1$ on a valid $M_2(\mathbb{C})$ QMS with intertwining curvature $1/2$.
   - **Repaired formalization**: `HasIntertwiningCurvature` restricts condition (d) to `0 ≤ t`, under which `HasIntertwiningCurvature.bakryEmery`, `hasIntertwiningCurvature_iff_exists_vecGenerator`, `HasIntertwiningCurvature.satisfiesGradEstAll`, and `HasIntertwiningCurvature.satisfiesGradEst` hold.

8. **Intertwining notation in `prop:Gamma_2_intertwining_QMS` (`Draft_2024_01_09_f.tex:1080`, `arXiv:2401.05179v1`; [`QMS/IntertwiningCriterion.lean`](Papers/arxiv_2401_05179/QMS/IntertwiningCriterion.lean))**:
   - The statement prints $\vec{\mathcal{L}}\partial = \partial\vec{\mathcal{L}}$ in place of $\vec{\mathcal{L}}\partial = \partial\mathcal{L}$. Using $\vec{\mathcal{L}}\partial = \partial\mathcal{L}$, `hasIntertwiningCurvature_iff_exists_vecGenerator` proves the exact equivalence as printed (with $\vec{\mathcal{L}} V_s = V_s \vec{\mathcal{L}}$ recovered automatically via frequency-difference symmetrization over $(V_t)$).

9. **Set equality vs. involutive pairing in `thm:intertwining_QMS_very_commuting` (`Draft_2024_01_09_f.tex:1247`, `arXiv:2401.05179v1`; [`QMS/AlickiGenerator.lean`](Papers/arxiv_2401_05179/QMS/AlickiGenerator.lean), [`QMS/CommutingJumps.lean`](Papers/arxiv_2401_05179/QMS/CommutingJumps.lean))**:
   - Writing $\{v_{j,k} : 1 \le j \le d_k\} = \{v_{j,k}^* : 1 \le j \le d_k\}$ as a set equality without multiplicity pairing allows an asymmetric jump operator with unequal multiplicity to satisfy the set equality while failing $\sigma$-GNS symmetry.
   - **Counterexample**: `Papers.arxiv_2401_05179.QuantumMarkovSemigroup.alicki_set_eq_counterexample` in [`QMS/CommutingJumps.lean`](Papers/arxiv_2401_05179/QMS/CommutingJumps.lean) exhibits $d = 3$, $\sigma = I_2$, $\omega = 0$, $v = (E_{01}, E_{01}, E_{10})$ on $M_2(\mathbb{C})$, where $\{v_j\} = \{v_j^*\}$ holds yet `alickiGenerator v ω` is not $I_2$-GNS-symmetric.
   - **Repaired formalization**: `alickiGenerator_isGNSSymmetric` and `alickiGenerator_isQMSGenerator` in [`QMS/AlickiGenerator.lean`](Papers/arxiv_2401_05179/QMS/AlickiGenerator.lean) and `sum_alickiGenerator_hasIntertwiningCurvature` in [`QMS/CommutingJumps.lean`](Papers/arxiv_2401_05179/QMS/CommutingJumps.lean) use an explicit pairing permutation / involution `inv : Equiv.Perm (Fin d)` satisfying `v (inv j) = (v j)ᴴ` and `ω (inv j) = -ω j`, while `sum_alickiGenerator_hasIntertwiningCurvature_of_range_eq` repairs the `Set.range` formulation via `Function.Injective` and nonvanishing `v k j ≠ 0` (constructing the canonical involution via `alickiInvOfRangeEq` and deriving frequency antisymmetry via `alicki_omega_neg_of_mod`).

10. **Middle cross terms in `lem:orthogonality_depolarizing` (`Draft_2024_01_09_f.tex:1454`, `arXiv:2401.05179v1`; [`QMS/Depolarizing.lean`](Papers/arxiv_2401_05179/QMS/Depolarizing.lean))**:
    - In the expansion of $\langle \partial e_{ij}, \partial e_{kl} \rangle_{\Lambda,\rho}$, the middle cross terms equal $-n^{-2}(\delta_{ip}\delta_{jp}\delta_{kq}\delta_{lq} + \delta_{pk}\delta_{pl}\delta_{iq}\delta_{jq})$ rather than $-2 n^{-2}\delta_{ip}\delta_{jp}\delta_{kq}\delta_{lq}$; both vanish when $k \ne l$, so `depolarizing_orthogonality_diag_offDiag` and `depolarizing_satisfiesGradEst` hold unchanged.
