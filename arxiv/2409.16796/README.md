# The Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erin Claire Carson and Jakub Hercík, *The Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods* (`arXiv:2409.16796`, 2025-03-27), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses.

## Formalization Notes

All references below refer to the compiled preprint `main.tex` (`arXiv:2409.16796`, dated 2025-03-27).

### 1. Preconditioned $\tilde{\mathbf{w}}_k$-gap bound in Section 4.5 (`main.tex`, lines 590–601)

- **Source statement**: In Section 4.5 (*Effects of preconditioning*, `main.tex` lines 590–601), the preconditioner application error $\delta_{\tilde{\mathbf{w}}_k}$ is modeled by
  $$\delta_{\tilde{\mathbf{w}}_k} = \delta_{\mathbf{M}^{-1}} \mathbf{w}_k, \qquad |\delta_{\mathbf{M}^{-1}}| \le f(n)\epsilon E,$$
  where $E$ has positive entries and $f(n)$ is polynomial in $n$. Immediately afterward, the preprint writes (`\eqref{deltatwk}`, lines 595–596, and `\eqref{wtildeboundpred}`, line 600):
  $$\|\delta_{\tilde{\mathbf{w}}_k}\| \le f(n)\epsilon \|\delta_{\mathbf{M}^{-1}}\|\|\mathbf{w}_k\| \le f(n)\epsilon \|\delta_{\mathbf{M}^{-1}}\|\|\mathbf{A}\|\|\tilde{\mathbf{r}}_k\| + O(\epsilon^2),$$
  $$\Delta_{\tilde{\mathbf{w}}'_k} \lesssim \big[2(c+3)\|\mathbf{M}^{-1}\| + 2f(n)\|\delta_{\mathbf{M}^{-1}}\|\big]\epsilon\|\mathbf{A}\|(\|\tilde{\mathbf{r}}_{k-1}\| + \|\tilde{\mathbf{r}}_k\|).$$
- **Note**: Because $|\delta_{\mathbf{M}^{-1}}| \le f(n)\epsilon E$ already scales $\delta_{\mathbf{M}^{-1}}$ by $f(n)\epsilon$, inserting $\|\delta_{\mathbf{M}^{-1}}\|$ in place of $\|E\|$ multiplies by an extra $f(n)\epsilon$ factor, making the $f(n)$ term $O(\epsilon^2)$ instead of $O(\epsilon)$. Under the literal hypothesis $|\delta_{\mathbf{M}^{-1}}| \le f(n)\epsilon E$, both inequalities fail on valid $2 \times 2$ inputs when $0 < f(n)\epsilon < 1$ (for `\eqref{deltatwk}`) or when $\|E\|$ is large relative to $\|\mathbf{M}^{-1}\|$ (for `\eqref{wtildeboundpred}`).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2409_16796.exists_counterexample_deltatwk` (`Papers/arxiv_2409_16796/WTildeGapBounds.lean`): constructs non-diagonal SPD $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, non-identity SPD $M = \mathrm{diag}(2, 1)$, strictly positive $E = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $f(n) = 1$, $\tilde{\mathbf{r}}_k = (1, 1)^T \neq 0$, $\mathbf{w}_k = A\tilde{\mathbf{r}}_k = (3, 3)^T$, and $\delta_{\mathbf{M}^{-1}}(\epsilon) = f(2)\epsilon E$, satisfying $|\delta_{\mathbf{M}^{-1}}(\epsilon)| \le f(2)\epsilon E$ for all $\epsilon \ge 0$, where $\|\delta_{\tilde{\mathbf{w}}_k}(\epsilon)\| = 6\sqrt{2}\,\epsilon$ strictly exceeds $f(2)\epsilon\|\delta_{\mathbf{M}^{-1}}(\epsilon)\|\|\mathbf{w}_k\| = 6\sqrt{2}\,\epsilon^2$ (at $\epsilon_0 = 1/4$) as well as $f(2)\epsilon\|\delta_{\mathbf{M}^{-1}}(\epsilon)\|\|A\|\|\tilde{\mathbf{r}}_k\| + C\epsilon^2 = (6\sqrt{2} + C)\epsilon^2$ for every $C \in \mathbb{R}$ as $\epsilon \to 0^+$ (disproving both inequalities in `\eqref{deltatwk}` and its `+ O(ε²)` asymptotic form).
  - `Papers.arxiv_2409_16796.exists_counterexample_wtildeboundpred` (`Papers/arxiv_2409_16796/WTildeGapBounds.lean`): constructs the same $A, M$, strictly positive $E = \begin{pmatrix} 1000 & 1 \\ 1 & 1000 \end{pmatrix}$, $f(n) = 1$, nonzero $\tilde{\mathbf{r}}_{k-1} = (1, 0)^T$, $\tilde{\mathbf{s}}_{k-1} = (0, 1)^T$, $\alpha_{k-1} = 1$, $\tilde{\mathbf{r}}_k = (1, -1)^T$, and exact vector/matvec arithmetic with $\delta_{\mathbf{M}^{-1}}(\epsilon) = f(2)\epsilon E$, where $\Delta_{\tilde{\mathbf{w}}'_k}(\epsilon) = 999\sqrt{2}\,\epsilon$ strictly exceeds $[2(2\sqrt{2}+3)\|\mathbf{M}^{-1}\| + 2f(2)\|\delta_{\mathbf{M}^{-1}}(\epsilon)\|]\epsilon\|\mathbf{A}\|(\|\tilde{\mathbf{r}}_{k-1}\| + \|\tilde{\mathbf{r}}_k\|) + C\epsilon^2 = (42 + 30\sqrt{2})\epsilon + (6006(1 + \sqrt{2}) + C)\epsilon^2$ at $\epsilon_0 = 10^{-3}$ and for every $C \in \mathbb{R}$ as $\epsilon \to 0^+$, giving a counterexample to the `\lesssim` (`+ O(ε²)`) interpretation of `\eqref{wtildeboundpred}`.
- **Amended statements in Lean**: Replacing $\|\delta_{\mathbf{M}^{-1}}\|$ by $\|E\|$ restores the intended $O(\epsilon)$ scaling and yields true inequalities via entrywise $\ell^2$ operator-norm monotonicity (`l2_opNorm_le_of_entryAbs_le`):
  - `Papers.arxiv_2409_16796.norm_deltaWTilde_le_repaired`: $\|\delta_{\tilde{\mathbf{w}}_k}\| \le f(n)\epsilon\|E\|\|\mathbf{w}_k\|$.
  - `Papers.arxiv_2409_16796.wTildeGap_repaired_le` and `isBigO_wTildeGap_repaired`: $\Delta_{\tilde{\mathbf{w}}'_k} \le \big[2(c+3)\|\mathbf{M}^{-1}\| + 2f(n)\|E\|\big]\epsilon\|\mathbf{A}\|(\|\tilde{\mathbf{r}}_{k-1}\| + \|\tilde{\mathbf{r}}_k\|) + O(\epsilon^2)$.

### 2. Minor typographical notes in the compiled text

The following benign typographical slips in `main.tex` are noted for completeness and handled directly in the formalization without affecting mathematical truth:
- Line 304: $\delta_{\sigma_k} = \sigma_k - \langle \mathbf{r_k}, \mathbf{s_k}\rangle \le \dots$ omits absolute-value bars around $\delta_{\sigma_k}$ (present in line 459).
- Line 380: refers to bounding $\mathbf{s_k}$ where the displayed equation (`\eqref{46}`) bounds $\mathbf{s_{k-1}}$; lines 385 and 392 cite `\eqref{42_2}` where `\eqref{42_1}` (the AXPY bound) is used.
- Line 576: the summary preconditioned $\nu$-gap bound omits the factor $\epsilon$ that is present in the derivation at line 321 (making the displayed line-576 inequality weaker for $\epsilon \le 1$; the formalization uses the derived line-321 bound with $\epsilon$).
- Line 801: in Algorithm 5 (`AFT-Pipe-PR-CG`), the computed quantity $\|\mathbf{w_{k-1}} - \mathbf{w'_{k-1}}\|$ is written as $\Delta_{\mathbf{w}'_k}$ and tested on line 805 as $\Delta_{\mathbf{w}'_{k-1}} > B_{\mathbf{w}'_{k-1}}$ (matching the delayed check in Algorithm 4, line 754).

## Source & Attribution

- **Title**: *The Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods*
- **Author(s)**: Erin Claire Carson, Jakub Hercík
- **Copyright**: Copyright © 2025 Erin Claire Carson, Jakub Hercík (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16796 (`arXiv:2409.16796v2`, dated 2025-03-27); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

Every formalizable mathematical definition, algorithm specification, exact-arithmetic equivalence, floating-point rounding bound, gap-bound derivation, silent-error detection criterion, rollback mechanism, and adaptive threshold termination property in Sections 2.2, 3.1, 4.1–4.3, 4.5, 5, 6, and Appendix A of `arXiv:2409.16796` is formalized on canonical `Matrix (Fin n) (Fin n) ℝ`, `EuclideanSpace ℝ (Fin n)`, and `FloatingPoint.IsFloatRound` carriers (`Papers.arxiv_2409_16796`).

Two boundaries apply:
1. **Empirical simulations excluded**: The Python IEEE-754 binary64 SuiteSparse bit-flip simulations, convergence curves, and summary tables (Sections 3, 4.4, 5, 6, and Appendix B) are numerical experiments rather than deductive mathematical theorems and are outside the formalization scope.
2. **Preconditioned $\tilde{\mathbf{w}}_k$-gap bound repair**: In Section 4.5, the literal bounds containing $\|\delta_{\mathbf{M}^{-1}}\|$ are $O(\epsilon^2)$ under $|\delta_{\mathbf{M}^{-1}}| \le f(n)\epsilon E$ and admit counterexamples (`exists_counterexample_deltatwk`, `exists_counterexample_wtildeboundpred`); the amended theorems (`norm_deltaWTilde_le_repaired`, `wTildeGap_repaired_le`) replace $\|\delta_{\mathbf{M}^{-1}}\|$ by $\|E\|$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section / Topic | Module (`Papers.arxiv_2409_16796`) | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. 2.2, 3.1, App. A (`HS-CG`, `Pipe-PR-CG`) | [`ExactArithmetic.lean`](Papers/arxiv_2409_16796/ExactArithmetic.lean) | `HSCGState`, `PipePRCGState`, `pipePRCGRun_eq_hscgRun`, `hscgRun_orthog`, `pipePRCGRun_nuPrime_eq_nu`, `pipePRCGRun_wPrime_eq_w`, `pipePRCGRun_mu_eq_sigma`, `exists_pipePRCG_nontrivial_fin_two` |
| Sec. 4 (`\eqref{41}`–`\eqref{42_3}`) | [`VectorRounding.lean`](Papers/arxiv_2409_16796/VectorRounding.lean) | `flDiv`, `flAxpy`, `flAxpySub`, `norm_flAxpy_sub_le`, `flInner`, `abs_flInner_sub_le`, `rowSupport`, `flMatVec`, `norm_flMatVec_sub_le`, `isBigO_flMatVec_sub`, `exists_vectorRounding_witness_fin_two` |
| Sec. 4.1, 4.3, 4.5 ($\nu$-gap & $\mu$-gap) | [`NuMuGapBounds.lean`](Papers/arxiv_2409_16796/NuMuGapBounds.lean) | `nuGap`, `nuGapBound`, `nuGapBoundPrecond`, `quadForm_nuGap_unprecond_le`, `quadForm_nuGap_precond_le`, `nuGap_flPrecond_le`, `nuGap_flUnprecond_le`, `muGap`, `muGapBound`, `muGap_le_muGapBound_of_bounds`, `muGap_flStep_le`, `exists_nuMuGap_witness_fin_two` |
| Sec. 4.2 ($\mathbf{w}$-gap) | [`WGapBounds.lean`](Papers/arxiv_2409_16796/WGapBounds.lean) | `wGap`, `wGapBound`, `wGapAlgBound`, `wGap_identity`, `wGap_flStep_le`, `wGap_flStep_le_algBound` |
| Sec. 4.5 ($\tilde{\mathbf{w}}$-gap & formalization notes repair) | [`WTildeGapBounds.lean`](Papers/arxiv_2409_16796/WTildeGapBounds.lean) | `wTildeGapBoundRepaired`, `exists_counterexample_deltatwk`, `exists_counterexample_wtildeboundpred`, `norm_deltaWTilde_le_repaired`, `wTildeGap_repaired_le`, `isBigO_wTildeGap_repaired`, `exists_wGap_witness_fin_two` |
| Sec. 4.3, 5, 6 (`Recover`, `FT-Pipe-PR-CG`, `AFT-Pipe-PR-CG`) | [`FaultTolerant.lean`](Papers/arxiv_2409_16796/FaultTolerant.lean) | `relMuDiff`, `relMuDiff_le_one_of_le`, `DetectionAlarm`, `detectionAlarm_iff_relMuDiff_of_le`, `RunOutcome`, `classifyRun`, `HistoryWindow`, `recoverWindow`, `xRedundancyStep`, `FTState`, `ftEvaluateAndRecover_restores_clean_state`, `AFTState`, `aft_false_positive_terminates`, `exists_endToEnd_pipePRCG_witness_fin_two` |
| Top-level umbrella | [`../arxiv-2409.16796.lean`](Papers/arxiv_2409_16796/) | Re-exports all six modules above |
