# Formalization of `arXiv:2412.16347`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dissipative energy functionals of passive linear time-varying systems**
by Riccardo Morandin and Dorothea Hinsen (`arXiv:2412.16347`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`.

## Source & Attribution

- **Title**: *Dissipative energy functionals of passive linear time-varying systems*
- **Author(s)**: Riccardo Morandin, Dorothea Hinsen
- **Copyright**: Copyright © 2024 Riccardo Morandin, Dorothea Hinsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16347 (`arXiv:2412.16347v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, lemma, theorem, corollary, remark, and mathematical example compiled in
`main.tex` (Sections 1–6 and Appendix A) is formalized in
`namespace Papers.arxiv_2412_16347` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix.Norms.L2Operator`, `MatrixOrder`, `Matrix.PosSemidef`, `Matrix.PosDef`,
`BoundedVariationOn`, `LocallyBoundedVariationOn`, `AbsolutelyContinuousOnInterval`,
`MeasureTheory.LocallyAbsolutelyContinuousOn`, `TauCeti.MemLpLocReal`, and
`TauCeti.cantorFunction`).

Two minor repairable discrepancies in Theorem 5.1 (`main.tex:919` and `main.tex:938, 944`) are
documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes); all downstream results (including Theorems 5.4, 5.7, and 6.3) are
proved in full under the sharp repaired statements.

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §1.2, §2.1, Def. 1.1, Def. 2.2, Def. 2.3, Def. 2.5 | `IsOpenInterval`, `LTVSystem`, `IsStateInputOutputSol`, `IsStorageFunction`, `IsPassive`, `quadStorage`, `IsFundamentalMatrix`, `IsWeaklyIncreasing`, `IsWeaklyDecreasing`, `IsRealAUC`, `IsMatrixAUC`, `IsMatrixAUCLoc` |
| `AppendixODE.lean` | Appendix A: Thm. A.1, Lem. A.5, Lem. A.6 | `genHolder_matrix`, `integralIsAC`, `inverseContinuous_cont`, `inverseContinuous_W11Loc` |
| `FundamentalSolution.lean` | Appendix A: Thm. A.2, Cor. A.3, Lem. A.4, Thm. A.7 | `solution_L1_existsUnique`, `solution_tv_exists`, `solution_tv_unique`, `solution_tv_causal`, `IsStateInputOutputSol.{zero,add,smul,sub}`, `fundamentalSolution_exists`, `fundamentalSolution_hom_eq`, `fundamentalSolution_isUnit`, `fundamentalSolution_variationOfConstants` |
| `AUC.lean` | §2.2–2.3: Rem. 2.1, Def. 2.2 TFAE, Exm. 2.6 (scalar) | `boundedVariationOn_matrix_iff_entries`, `W11_subset_BV`, `BV_subset_Linfty`, `bv_lebesgue_splitting_real`, `bv_lebesgue_splitting_hermitian`, `realAUC_tfae`, `cantor_mem_BV_not_AUC`, `reverseCantor_mem_AUC_not_W11` |
| `AUCMatrix.lean` | §2.3: Thm. 2.4, inclusions, Exm. 2.6 (matrix), Lem. 2.7, Lem. 2.8, Thm. 2.9 | `matrixAUC_tfae`, `W11Loc_imp_matrixAUCLoc`, `matrixAUCLoc_imp_locallyBV`, `cantorMatrix_BV_not_AUC`, `reverseCantorMatrix_AUC_not_W11`, `auc_exists_leftLim_rightLim`, `auc_jumps`, `auc_congruence`, `aucLoc_congruence`, `weaklyDecreasing_iff_auc_and_deriv_nonpos` |
| `Regularity.lean` | §3: Lem. 3.1, Thm. 3.2, Lem. 3.3, Thm. 3.4 | `passiveInequality`, `passiveInequality_quad`, `storageFunction_auc`, `storageFunction_discontinuities`, `storageFunction_rightLimit` |
| `AvailableStorage.lean` | §4: Def. 4.1, Thm. 4.2, Cor. 4.3, Cor. 4.4 | `availableStorage`, `availableStorage_tfae`, `availableStorage_isStorageFunction`, `availableStorage_minimum_and_auc`, `passive_exists_quadraticStorage` |
| `QLFactorization.lean` | §5: Block form & `W^{1,1}_loc` QL factorization | `HasNullSpaceBlockForm`, `HasNullSpaceBlockForm.lowerTriangular_congruence`, `exists_ql_factorization_W11Loc` |
| `NullSpaceChain.lean` | §5: Thm. 5.1 (1)–(3) & errata counterexamples | `nullspaceDec_ker_chain`, `nullspaceDec_rank_chain_literal_counterexample`, `nullspaceDec_leftLim_rank_literal_counterexample`, `nullspaceDec_rank_chain`, `nullspaceDec_rank_antitone`, `nullspaceDec_constant_congruence` |
| `NullSpaceWeaklyDecreasing.lean` | §5: Cor. 5.2, Rem. 5.3, finite rank drops | `nullspaceDec_finite_rankDrops`, `nullspaceDec_explicit_basis`, `nullspaceDec_subblock_auc` |
| `NullSpaceStorage.lean` | §5: Thm. 5.4, Exm. 5.6, Thm. 5.7 | `nsd_Q_rank_antitone`, `nsd_Q_invertible_congruence`, `nsd_Q_unitary_congruence`, `nsd_Q_W11Loc`, `nsd_Q`, `example_unitary_not_sufficient`, `exists_passive_LTV_iff_congruence_weaklyDecreasing` |
| `KernelCondition.lean` | §6: Lem. 6.1, Lem. 6.2, Thm. 6.3 | `ae_nonneg_of_integral_nonneg`, `ae_zero_of_integral_zero`, `kernelInclusion` |
| `MassSpringDamper.lean` | §6: Exm. 6.4 (mass-spring-damper system) | `msdSystem`, `msdQ`, `msd_W11Loc_storage_iff`, `msdBreakingStiffness`, `msdBreaking_aucLoc_not_W11Loc`, `msdBreaking_nullSpaceBlockForm`, `msdBreaking_kernels`, `msdBreaking_isStorageFunction`, `msdBreaking_isPassive` |

## Formalization Notes

The following two minor repairable discrepancies were found in the compiled LaTeX source
`main.tex` (`arXiv:2412.16347v1`). Both are formally documented
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit
counterexamples on genuine carriers and sharp repaired statements; all downstream theorems
in the paper hold under the repaired statements.

### 1. Non-strict inequalities in Theorem 5.1(2) (`main.tex:919`, `arXiv:2412.16347v1`)

- **Compiled statement**: In Theorem 5.1(2) (Eq. (11), `main.tex:919–923`), the rank chain
  $$\operatorname{rank}(Q(t_{-1})) \ge \operatorname{rank}\!\left(\lim_{t \to t_0^-} Q(t)\right) \ge \operatorname{rank}(Q(t_0)) \ge \operatorname{rank}\!\left(\lim_{t \to t_0^+} Q(t)\right) \ge \operatorname{rank}(Q(t_1))$$
  is stated for all $t_{-1}, t_0, t_1 \in \mathbb{T}$ satisfying non-strict inequalities
  $t_{-1} \le t_0 \le t_1$ (whereas Theorem 5.1(1), `main.tex:912`, correctly requires strict
  inequalities $t_{-1} < t_0 < t_1$).
- **Counterexample**: On $\mathbb{T} = \mathbb{R}$ and $n = 1$, let $Q(t) = I_1$ for $t < 0$ and
  $Q(t) = 0$ for $t \ge 0$. Then $Q \in \mathrm{AUC}_{\mathrm{loc}}(\mathbb{R}, \mathbf{S}_+^1(\mathbb{C}))$
  is weakly monotonically decreasing, yet at $t_{-1} = t_0 = t_1 = 0$ we have
  $\operatorname{rank}(Q(0)) = 0 < 1 = \operatorname{rank}(\lim_{t \to 0^-} Q(t))$.
  Formally proved in
  `Papers.arxiv_2412_16347.nullspaceDec_rank_chain_literal_counterexample`.
- **Sharp repair**: The four-step rank chain holds for all $t_{-1} < t_0 < t_1$ in $\mathbb{T}$
  (`Papers.arxiv_2412_16347.nullspaceDec_rank_chain`), and the direct rank monotonicity
  $\operatorname{rank}(Q(t_0)) \ge \operatorname{rank}(Q(t_1))$ holds for all $t_0 \le t_1$ in
  $\mathbb{T}$ (`Papers.arxiv_2412_16347.nullspaceDec_rank_antitone`).

### 2. Left-limit block size in Theorem 5.1(3) (`main.tex:938, 944`, `arXiv:2412.16347v1`)

- **Compiled statement**: In Theorem 5.1(3) (Eq. (12b), `main.tex:938–946`), the paper states that
  $$\lim_{s \to t^\pm} \widetilde{Q}(s) = \begin{bmatrix} \widetilde{Q}_{11}^\pm(t) & 0 \\ 0 & 0_{n - r_\pm(t)} \end{bmatrix}$$
  with $\widetilde{Q}_{11}^\pm(t) \in \mathbf{S}_{++}^{r_\pm(t)}(\mathbb{C})$ where
  $r_\pm(t) := \lim_{s \to t^\pm} \operatorname{rank}(Q(s))$. The same one-sided limit block
  structure is also invoked in Theorem 5.4(2)–(3) (`main.tex:1034–1036`).
- **Counterexample**: For the left limit ($s \to t^-$), the identity
  $\operatorname{rank}(\lim_{s \to t^-} Q(s)) = r_-(t)$ can fail even when $Q$ is continuous and
  locally Lipschitz ($W^{1,1}_{\mathrm{loc}}$). On $\mathbb{T} = \mathbb{R}$ and $n = 1$, take
  $Q(t) = \max(-t, 0) \cdot I_1$. Then $Q \in \mathrm{AUC}_{\mathrm{loc}}(\mathbb{R}, \mathbf{S}_+^1(\mathbb{C}))$
  is weakly monotonically decreasing, $\operatorname{rank}(Q(s)) = 1$ for all $s < 0$ so
  $r_-(0) = 1$, yet $\lim_{s \to 0^-} Q(s) = 0$ has rank $0$. Hence for every invertible
  $V \in \mathrm{GL}_1(\mathbb{C})$, $\lim_{s \to 0^-} V^{\mathrm{H}} Q(s) V = 0$ cannot have a
  $1 \times 1$ positive definite leading block.
  Formally proved in
  `Papers.arxiv_2412_16347.nullspaceDec_leftLim_rank_literal_counterexample`.
- **Sharp repair**: For the right limit ($s \to t^+$), $\operatorname{rank}(\lim_{s \to t^+} Q(s)) = r_+(t)$
  holds unconditionally (`Papers.arxiv_2412_16347.nullspaceDec_rank_tendsto_right`), so the
  positive definite leading block of $\lim_{s \to t^+} \widetilde{Q}(s)$ has exact size $r_+(t)$.
  For the left limit ($s \to t^-$), the leading positive definite block of
  $\lim_{s \to t^-} \widetilde{Q}(s)$ has exact size
  $\operatorname{rank}(\lim_{s \to t^-} Q(s)) \le r_-(t)$
  (`Papers.arxiv_2412_16347.nullspaceDec_rank_tendsto_left`,
  `Papers.arxiv_2412_16347.nullspaceDec_constant_congruence`,
  `Papers.arxiv_2412_16347.nsd_Q_invertible_congruence`,
  `Papers.arxiv_2412_16347.nsd_Q_unitary_congruence`).
