# A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations (`arXiv:2407.06888v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, theorems, and corollaries of:

> Sahel Vahedi Noori, Bin Hu, Geir Dullerud, and Peter Seiler, *"A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations"*, `arXiv:2407.06888v2` (2024).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Sahel Vahedi Noori, Bin Hu, Geir Dullerud, and Peter Seiler, *"A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations"* (`arXiv:2407.06888v2`).

---

### 1. Theorem 2 (`main.tex:585–593` in `arXiv:2407.06888v2`)

#### Source Statement

Theorem 2 (`main.tex:585–593` of `arXiv:2407.06888v2`) states that for a function $F : \mathbb{R}^{n_v} \to \mathbb{R}^{n_v}$,

$$
F \in QC(\mathcal{M}_c) \iff F = \Phi \text{ or } F = \Phi^{\mathrm{flip}},
$$

where $\Phi$ is the repeated ReLU and $\Phi^{\mathrm{flip}}(v) = -\Phi(-v)$ is the flipped ReLU.

#### Note

Without an additional structural or regularity hypothesis on $F$ (such as coordinatewise decoupling or continuity) and the dimension condition $n_v \ne 1$, the forward implication ($\Rightarrow$) does not hold for arbitrary functions $F : \mathbb{R}^{n_v} \to \mathbb{R}^{n_v}$:

1. **Dimension $n_v = 1$ (even for continuous, coordinatewise functions)**: When $n_v = 1$, there are no off-diagonal index pairs $i \ne j$ available for Equations (19) and (20) (`main.tex:619–638`). For $v \ge 0$, $\phi(v) = v$ and $\phi^{\mathrm{flip}}(v) = 0$; for $v \le 0$, $\phi(v) = 0$ and $\phi^{\mathrm{flip}}(v) = v$. Consequently, the constant zero map $F(v) = 0$ satisfies $F(v) \in \{\phi(v), \phi^{\mathrm{flip}}(v)\}$ for every $v \in \mathbb{R}$ (and similarly for the identity map $F(v) = v$). Because every quadratic constraint inequality $\begin{bmatrix} v \\ F(v) \end{bmatrix}^\top M \begin{bmatrix} v \\ F(v) \end{bmatrix} \ge 0$ (Equation (2) in Definition 1, `main.tex:229–240`) is evaluated pointwise at a single input $v$ and holds for both $w = \Phi(v)$ and $w = \Phi^{\mathrm{flip}}(v)$ whenever $M \in \mathcal{M}_c$ (Proposition 1 in Section 3.2, `main.tex:572–574`), both $F(v) = 0$ and $F(v) = v$ belong to $QC(\mathcal{M}_c)$ for $n_v = 1$, whereas neither equals $\Phi$ or $\Phi^{\mathrm{flip}}$.
2. **Dimension $n_v \ge 2$ for general (discontinuous, non-coordinatewise) functions**: Because membership in $QC(\mathcal{M}_c)$ is a pointwise condition in $v \in \mathbb{R}^{n_v}$ and every $M \in \mathcal{M}_c$ is satisfied by both $\Phi(v)$ and $\Phi^{\mathrm{flip}}(v)$, any map $F : \mathbb{R}^{n_v} \to \mathbb{R}^{n_v}$ satisfying $F(v) \in \{\Phi(v), \Phi^{\mathrm{flip}}(v)\}$ at each $v \in \mathbb{R}^{n_v}$ belongs to $QC(\mathcal{M}_c)$. In the proof of Theorem 2 (`main.tex:612` and `main.tex:628–642`), writing $F_i(v) = F_i(v_i)$ implicitly treats the branch choice $F_i(v) \in \{0, v_i\}$ as depending only on the $i$-th coordinate $v_i$ rather than on the full input vector $v$. Without coordinatewise decoupling or continuity, defining $F(v) = \Phi(v)$ when $v_1 \ge 0$ and $F(v) = \Phi^{\mathrm{flip}}(v)$ when $v_1 < 0$ yields $F \in QC(\mathcal{M}_c)$, while evaluating at $v = (1, 0, \dots, 0)$ and $v' = (-1, 0, \dots, 0)$ (or $(1, 1, \dots)$ and $(-1, -1, \dots)$) shows $F \ne \Phi$ and $F \ne \Phi^{\mathrm{flip}}$.

#### Formalized Counterexamples and Amended Statements

In `Papers/arxiv_2407_06888/CompleteQCs.lean` (inside `namespace Papers.arxiv_2407_06888`):

- **Exact unrestricted characterization**:
  - `satisfiesQCSet_completeQCSet_iff_forall_eq_or`: proves that for every $n \in \mathbb{N}$ and arbitrary $F : (\mathrm{Fin}\, n \to \mathbb{R}) \to (\mathrm{Fin}\, n \to \mathbb{R})$,
    `SatisfiesQCSet (completeQCSet n) F ↔ ∀ v, F v = repeatedRelu n v ∨ F v = flippedRelu n v`.
  - `satisfiesQCSet_completeQCSet_fin_one_iff`: proves that for $n = 1$, $F \in QC(\mathcal{M}_c)$ if and only if $\forall v,\, F(v) = 0 \lor F(v) = v$.
- **Compiling counterexamples to the unrestricted biconditional**:
  - `not_thm_ReLUQCs2_fin_one`: exhibits a continuous, coordinatewise map $F : (\mathrm{Fin}\, 1 \to \mathbb{R}) \to (\mathrm{Fin}\, 1 \to \mathbb{R})$ (namely $F = \mathrm{id}$, i.e., $F(v) = v$) satisfying `SatisfiesQCSet (completeQCSet 1) F` with $F \ne \Phi$ and $F \ne \Phi^{\mathrm{flip}}$.
  - `not_thm_ReLUQCs2_of_one_le` and `not_thm_ReLUQCs2_fin_two`: for every $n \ge 1$ (and concretely $n = 2$), exhibit an explicit map $F : (\mathrm{Fin}\, n \to \mathbb{R}) \to (\mathrm{Fin}\, n \to \mathbb{R})$ satisfying `SatisfiesQCSet (completeQCSet n) F` with $F \ne \Phi$ and $F \ne \Phi^{\mathrm{flip}}$.
- **Sharp repaired characterizations**:
  - `satisfiesQCSet_completeQCSet_of_two_le_coordinatewise_iff` and `satisfiesQCSet_completeQCSet_of_coordinatewise_iff`: under $2 \le n$ (or $n \ne 1$) and coordinatewise decoupling ($\exists f,\, \forall v\, i,\, F(v)_i = f_i(v_i)$, matching `main.tex:612`), $F \in QC(\mathcal{M}_c) \iff F = \Phi \lor F = \Phi^{\mathrm{flip}}$.
  - `satisfiesQCSet_completeQCSet_of_two_le_continuous_iff` and `satisfiesQCSet_completeQCSet_of_continuous_iff`: under $2 \le n$ (or $n \ne 1$) and `Continuous F` (using connectedness of $\mathbb{R}^n \setminus \{0\}$ for $n \ge 2$), $F \in QC(\mathcal{M}_c) \iff F = \Phi \lor F = \Phi^{\mathrm{flip}}$.

## Source & Attribution

- **Title**: *A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations*
- **Author(s)**: Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler
- **Copyright**: Copyright © 2024 Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06888 (`arXiv:2407.06888v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2407_06888` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

- **Sections 2–5 & Appendices A–B**: Every compiled definition, lemma, proposition, theorem, and corollary in `arXiv:2407.06888v2` is formalized on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Real.relu`, `TauCeti.Neuromanifold.reluActivation`, `TauCeti.Neuromanifold.MLPSpec`, `Matrix.IsCopositive`, `Matrix.householder`, `doublyStochastic`, `EuclideanSpace`, and `lp`).
- **Theorem 2**: The unrestricted statement $QC(\mathcal{M}_c) = \{\Phi, \Phi^{\mathrm{flip}}\}$ does not hold for $n_v = 1$ (where $F = 0$ and $F = \mathrm{id}$ belong to $QC(\mathcal{M}_c)$) or for discontinuous non-coordinatewise maps when $n_v \ge 2$. `CompleteQCs.lean` proves the exact pointwise characterization (`satisfiesQCSet_completeQCSet_iff_forall_eq_or`), compiling counterexamples to the unrestricted claim (`not_thm_ReLUQCs2_fin_one`, `not_thm_ReLUQCs2_of_one_le`, `not_thm_ReLUQCs2_fin_two`), and sharp repaired characterizations under $n_v \ne 1$ for coordinatewise maps (`satisfiesQCSet_completeQCSet_of_coordinatewise_iff`) and continuous maps (`satisfiesQCSet_completeQCSet_of_continuous_iff`). See `## Formalization Notes` for details.
- **Section 6 (Numerical Examples)**: Sections 6.1 and 6.2 report numerical semidefinite-programming (SDP) gain curves, solver runtimes, and Monte Carlo lower-bound sampling. For Section 5.2 (Theorem 6), `StabilityAndRelaxations.lean` proves a concrete well-posed discrete-time LTI interconnection witness with nontrivial implicit algebraic loop ($D_{11} \ne 0$) and strict LMI feasibility (`exists_wellPosed_ltiSystem_and_strictLMI_witness`), together with an unstable plant sanity witness showing `inducedL2Gain G = ⊤` when no finite $\ell_2$-gain bound exists (`exists_wellPosed_ltiSystem_infinite_inducedL2Gain`). For Section 6.2, `LipSDP.lean` formalizes multi-layer feedforward ReLU networks on canonical `TauCeti.Neuromanifold.MLPSpec` (`reluMLPSpec`), the stacked LipSDP LMI (`lipSdpLMI`), the analytical Euclidean Lipschitz bound theorems (`mlpSpec_lipschitz_of_incQC`, `reluMLPSpec_lipschitz_of_incQC`, and `reluMLPSpec_lipschitz_of_mem_completeIncQCSet`), and concrete verified feasibility certificates on the Section 6.2 two-hidden-layer network (`exists_reluMLPSpec_lipSdp_witness` and `exists_reluMLPSpec_lipSdp_completeInc_witness`).

## Module & Section Mapping

| Module | Source Sections & Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_06888/Defs.lean` | Sec. 2.1–2.3, 3.1–3.4, 4.1–4.2 (Eqs. (2), (3), (4), (6), (7), (28)) | `repeatedRelu`, `flippedRelu`, `SatisfiesQC`, `SatisfiesQCSet`, `SatisfiesIncQC`, `SatisfiesIncQCSet`, `IsSignDiag`, `IsDoublyHyperdominant`, `IsCopositiveRelaxed`, `qcSet1`, `qcSet2`, `qcSet3`, `completeQCSet`, `incQcSet1`, `incQcSet2`, `completeIncQCSet`, `pwlSlopeActivation`, `pwlSlopeQCSet`, `householderActivation`, `householderQCSet` |
| `Papers/arxiv_2407_06888/CompleteQCs.lean` | Sec. 2.2, 3.1–3.2, App. A (Lemma 2, Theorem 1, Lemma 3, Theorem 2) | `relu_satisfiesQCSet_qcSet1`, `relu_satisfiesQCSet_qcSet2`, `relu_satisfiesQCSet_qcSet3`, `relu_satisfiesQC_iff_mem_completeQCSet`, `completeQCSet_eq_setOf_satisfiesQC`, `qcSet1_subset_completeQCSet`, `qcSet2_subset_completeQCSet`, `qcSet3_subset_completeQCSet`, `relu_satisfiesQCSet_existing`, `satisfiesQCSet_flippedRelu_iff`, `satisfiesQCSet_completeQCSet_iff_forall_eq_or`, `satisfiesQCSet_completeQCSet_of_coordinatewise_iff`, `satisfiesQCSet_completeQCSet_of_continuous_iff`, `not_thm_ReLUQCs2_fin_one`, `not_thm_ReLUQCs2_of_one_le` |
| `Papers/arxiv_2407_06888/IncrementalQCs.lean` | Sec. 2.3, 3.3–3.4, App. B (Theorem 3, Proposition 2, Lemma 4, Theorem 4) | `relu_satisfiesIncQCSet_incQcSet1`, `relu_satisfiesIncQC_iff_mem_completeIncQCSet`, `completeIncQCSet_eq_setOf_satisfiesIncQC`, `incQcSet1_subset_completeIncQCSet`, `scalar_relu_incQC_ineq`, `doublyHyperdominant_zeroRowSum_eq_sum_rankOne`, `relu_satisfiesIncQCSet_incQcSet2`, `incQcSet2_subset_completeIncQCSet`, `exists_nontrivial_mem_incQcSet2_fin_three` |
| `Papers/arxiv_2407_06888/AffineExtensions.lean` | Sec. 4.1–4.2 (Lemma 5, Corollary 2, Theorem 5) | `affineTransformMap`, `affineTransformLift`, `affineTransformLiftInv`, `affineTransform_satisfiesQC_of_isUnit`, `affineTransform_satisfiesQC_iff_of_isUnit`, `pwlSlopeActivation_satisfiesQC_iff`, `pwlSlopeActivation_leakyRelu_satisfiesQC_iff`, `householderActivation_satisfiesQC_iff`, `maxMinActivation_satisfiesQC_iff` |
| `Papers/arxiv_2407_06888/StabilityAndRelaxations.lean` | Sec. 5.1–5.4 (Theorem 6, Eq. (51), Lemma 6, Theorem 7) | `LtiSystem`, `IsWellPosedLti`, `IsClosedLoopTrajectory`, `existsUnique_closedLoopTrajectory`, `IsInternallyStable`, `HasL2GainBound`, `HasFiniteL2Gain`, `inducedL2Gain`, `inducedL2Gain_eq_top_iff`, `inducedL2Gain_lt_ofReal_iff`, `stabilityLMI`, `stabilityLMI_eq_explicit_fromBlocks`, `lti_relu_internallyStable_and_inducedL2Gain_lt`, `relaxedQcSet2`, `relaxedCompleteQCSet`, `relaxedQcSet2_subset_qcSet2`, `relaxedCompleteQCSet_subset_completeQCSet`, `qcSet1_subset_relaxedCompleteQCSet`, `relaxedQcSet2_subset_relaxedCompleteQCSet`, `qcSet3_subset_relaxedCompleteQCSet`, `qcSet12_eq_qcSet123`, `relaxedQcSet12_eq_relaxedQcSet123`, `exists_wellPosed_ltiSystem_and_strictLMI_witness`, `exists_wellPosed_ltiSystem_infinite_inducedL2Gain` |
| `Papers/arxiv_2407_06888/LipSDP.lean` | Sec. 6.2 | `reluMLPSpec`, `stackedDim`, `stackedIdxEquiv`, `lipSdpA`, `lipSdpB`, `lipSdpC`, `lipSdpD`, `lipSdpLMI`, `mlpSpec_lipschitz_of_incQC`, `reluMLPSpec_lipschitz_of_incQC`, `reluMLPSpec_lipschitz_of_mem_completeIncQCSet`, `exists_reluMLPSpec_lipSdp_witness`, `exists_reluMLPSpec_lipSdp_completeInc_witness` |
| `Papers/arxiv_2407_06888.lean` | Public umbrella module | Re-exports all six submodules above |
