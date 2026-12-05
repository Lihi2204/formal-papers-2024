# Formalization of `arXiv:2407.16998v2`: *Proximal Projection Method for Stable Linearly Constrained Optimization*

## Formalization Notes

All items below concern compiled mathematical statements and proofs in Howard Heaton, *Proximal Projection Method for Stable Linearly Constrained Optimization*, `arXiv:2407.16998v2` (`main-v2.tex`). Compiling Lean 4 counterexamples on genuine carriers (`Matrix`, `EuclideanSpace`, `EmdFlux`) and the amended theorems are formalized in `Papers/arxiv_2407_16998/Projection.lean`, `Papers/arxiv_2407_16998/TransportEMD.lean`, and `Papers/arxiv_2407_16998/Applications.lean`.

---

### 1. Omitted `- b` Term in Appendix A Statement of Lemma A.1 (Appendix A, Equation (24), line 993)

- **Source statement (`arXiv:2407.16998v2`, line 993)**: Lemma A.1 states that when Conditions `(C2)` and `(C3)` hold and $\|Ax - b\| > \varepsilon$, there exists a unique $\tau_x \in \mathbb{R}$ satisfying $0 < \tau_x \le \sigma_{\max}(A)^2 / (\|Ax - b\| - \varepsilon)$ such that
  $$
  \tau_x \|(AA^\top + \varepsilon\tau_x)^{-1} Ax\| = 1.
  $$
  (The same typographical omission of `- b` also appears in the final display of the proof of Proposition 1 on line 1253, and the identity matrix factor $\mathrm{I}$ is omitted from $\varepsilon\tau_x \mathrm{I}$ in Equation (24) and Equation (33) on line 1390.)
- **Note**: The vector inside the norm is $Ax - b$ (matching Equation (9) on line 303 and $\phi(\tau)$ on line 1000), not $Ax$. When $Ax = 0$ and $\|b\| > \varepsilon$, the printed left-hand side $\tau \|(AA^\top + \varepsilon\tau \mathrm{I})^{-1}(Ax)\|$ vanishes identically for all $\tau \in \mathbb{R}$ and never equals $1$.
- **Lean verification**: Amended in `existsUnique_tau_spec`, `tauParam`, `tauParam_mul_norm_eq_one`, and `projConstraint_eq_of_lt`; disproved as printed on $A = (1)$, $b = (2)$, $\varepsilon = 0$, $x = (0)$ by `exists_counterexample_lemma_tau_missing_sub_b` in `Papers/arxiv_2407_16998/Projection.lean`.

---

### 2. Reversed Inequality in Step 4 of the Proof of Lemma A.1 (Appendix A, Equation (28d), line 1119)

- **Source statement (`arXiv:2407.16998v2`, lines 1118–1119)**: In Step 4 of the proof of Lemma A.1, for $\varepsilon > 0$ and $\tau > 0$, the derivative of $\phi(\tau) = \|\tau(AA^\top + \varepsilon\tau\mathrm{I})^{-1}(Ax - b)\|^2$ is bounded by
  $$
  \phi'(\tau)
  = \sum_{i=1}^m \frac{2\hat{\sigma}_i^2 \tau}{(\hat{\sigma}_i^2 + \varepsilon\tau)^3} \cdot (U^\top(Ax - b))_i^2
  \ge \frac{2}{\varepsilon^3 \tau^2} \cdot \sum_{i=1}^m \hat{\sigma}_i^2 (U^\top(Ax - b))_i^2.
  $$
- **Note**: Since $\hat{\sigma}_i^2 \ge 0$, $\varepsilon > 0$, and $\tau > 0$, we have $\hat{\sigma}_i^2 + \varepsilon\tau \ge \varepsilon\tau > 0$, so $(\hat{\sigma}_i^2 + \varepsilon\tau)^{-3} \le (\varepsilon\tau)^{-3}$ and therefore
  $$
  \frac{2\hat{\sigma}_i^2 \tau}{(\hat{\sigma}_i^2 + \varepsilon\tau)^3}
  \le \frac{2\hat{\sigma}_i^2 \tau}{\varepsilon^3 \tau^3}
  = \frac{2}{\varepsilon^3 \tau^2} \hat{\sigma}_i^2,
  $$
  reversing the inequality whenever any term is positive. The conclusion $\phi'(\tau) > 0$ (strict monotonicity of $\phi$ on $(0, +\infty)$) nonetheless holds because $A^\top(Ax - b) \neq 0$ implies at least one index $i$ has both $\hat{\sigma}_i > 0$ and $(U^\top(Ax - b))_i \neq 0$, making that single summand strictly positive while all other summands are nonnegative.
- **Lean verification**: Repaired by direct termwise strict positivity in `existsUnique_tau_spec`; disproved as written at $\sigma = \varepsilon = \tau = 1$ (where $\frac{2}{8} < 2$) by `exists_counterexample_lemma_tau_step4_ineq` in `Papers/arxiv_2407_16998/Projection.lean`.

---

### 3. Stale Residual in Algorithm 3 (`PP-SPCP`) Line 6 (Section 3.2, Algorithm 3, Line 6, line 522)

- **Source statement (`arXiv:2407.16998v2`, lines 514–531)**: In Algorithm 3 (`PP-SPCP`), after updating $Z_L$ and $Z_S$ in Lines 4–5, Line 6 computes
  $$
  \mu \leftarrow \max\left\{\frac{\|X_L + X_S - M\|_F - \varepsilon}{2\|X_L + X_S - M\|_F},\ 0\right\}
  $$
  using the previous primal iterates $(X_L, X_S)$ rather than $(Z_L, Z_S)$, before setting $X_L \leftarrow Z_L - \mu(Z_L + Z_S - M)$ and $X_S \leftarrow Z_S - \mu(Z_L + Z_S - M)$ in Lines 7–8.
- **Note**: By Lemma 3.1 (SPCP Projection), projecting the updated pair $(Z_L, Z_S)$ onto $\mathcal{C} = \{(X_L, X_S) : \|X_L + X_S - M\|_F \le \varepsilon\}$ requires $\mu_Z = \max\{0, (\|Z_L + Z_S - M\|_F - \varepsilon) / (2\|Z_L + Z_S - M\|_F)\}$. Because the previous primal iterate $(X_L, X_S)$ is already feasible ($\|X_L + X_S - M\|_F \le \varepsilon$, and equals $0$ at initialization $(X_L^0, X_S^0) = (M, 0)$), the literal Line 6 formula evaluates to $\mu = 0$ and sets $(X_L^1, X_S^1) = (Z_L^1, Z_S^1)$, violating feasibility.
- **Lean verification**: Amended in `ppSpcpIter` (establishing feasibility in `ppSpcpIter_feasible` and convergence in `tendsto_ppSpcpIter`); disproved for the literal Line 6 update on $M = \operatorname{diag}(2, 0) \in \mathbb{R}^{2 \times 2}$ with $\lambda = 1$, $\varepsilon = 1/2$, $\alpha = 1$ by `exists_counterexample_alg3_spcp_old_iterates` in `Papers/arxiv_2407_16998/Applications.lean`.

---

### 4. Omitted $+\mu_k(Z_L^k + Z_S^k - M)$ Term in SPCP Auxiliary Updates and Proximal Gradient Equivalence Claim (Section 3.2 Remark, lines 491–495; Appendix C.2, Equations (43a)–(43b) and line 1437)

- **Source statement (`arXiv:2407.16998v2`, lines 491–495 and 1430–1437)**: Substituting the SPCP proximal formula (41) and projection formula from Lemma 3.1 into the iteration (11) is stated in Appendix C.2 Equations (43a)–(43b) as yielding
  $$
  Z_L^{k+1} = \mathrm{svt}\bigl(Z_L^k - 2\mu_k(Z_L^k + Z_S^k - M),\ \alpha\bigr), \qquad
  Z_S^{k+1} = \mathrm{shrink}_1\bigl(Z_S^k - 2\mu_k(Z_L^k + Z_S^k - M),\ \lambda\alpha\bigr),
  $$
  and Section 3.2 Remark ("Similarity of PP to Proximal Gradient", lines 491–495) and line 1437 state that when $\varepsilon = 0$, the sequence $\{Z^k\}$ generated by PP coincides with the Proximal Gradient sequence $\{X^k\}$ in Equations (55a)–(55b) (with penalty parameter $\mu = \alpha$).
- **Note**: Substituting $X_L^k = Z_L^k - \mu_k R^k$ and $X_S^k = Z_S^k - \mu_k R^k$ (where $R^k := Z_L^k + Z_S^k - M$) into $Z^{k+1} = Z^k + \mathrm{prox}_{\alpha f}(2X^k - Z^k) - X^k$ gives $2X^k - Z^k = Z^k - 2\mu_k R^k$ and $Z^k - X^k = \mu_k R^k$, so the exact update is
  $$
  Z_L^{k+1} = \mathrm{svt}(Z_L^k - 2\mu_k R^k,\ \alpha) + \mu_k R^k, \qquad
  Z_S^{k+1} = \mathrm{shrink}_1(Z_S^k - 2\mu_k R^k,\ \alpha\lambda) + \mu_k R^k.
  $$
  Equations (43a)–(43b) omit the trailing $+\mu_k R^k$ term. When $\varepsilon = 0$, for $M = (2) \in \mathbb{R}^{1 \times 1}$, $\lambda = 1$, $\alpha = 1$, and initialization $(Z_L^0, Z_S^0) = (M, 0)$, step $k = 1$ gives $Z^1 = ((1), (0)) = X^{\mathrm{PG}, 1}$, but at step $k = 2$ (where $\mu_1 = 1/2$ and $R^1 = (-1)$) the true PP auxiliary iterate is $Z^2 = ((1/2), (-1/2))$, whereas both the truncated Equations (43a)–(43b) formula and the Proximal Gradient sequence Equations (55a)–(55b) remain at $((1), (0))$.
- **Lean verification**: Exact update proved in `ppSpcpIterZ_succ_eq`; disproved for both Equations (43a)–(43b) and Equations (55a)–(55b) at $k = 2$ by `exists_counterexample_spcp_eq43_and_pg` in `Papers/arxiv_2407_16998/Applications.lean`.

---

### 5. Missing Hypotheses, Matrix Dimension Mismatch, and Omitted Transpose in Lemma 3.2 (EMD Projection) (Section 3.3, Equations (16)–(18) and Lemma 3.2, lines 655–701; Algorithm 4, Line 8, line 610; Appendix C.3, lines 1574–1641)

- **Source statement (`arXiv:2407.16998v2`, lines 672–701)**: Lemma 3.2 states without additional hypotheses on $\varepsilon, \rho^0, \rho^1$ that for $\mathcal{C} \triangleq \{m : \|\mathrm{div}(m) + \rho^1 - \rho^0\|_F \le \varepsilon\}$ and $U\Sigma V^\top$ the SVD of $K$, when $\|\mathrm{div}(z) + \rho^1 - \rho^0\|_F > \varepsilon$,
  $$
  \mathcal{P}_{\mathcal{C}}(z) = z - K^\top U \begin{bmatrix} Y_\tau \\ Y_\tau^\top \end{bmatrix} U^\top,
  \qquad
  (Y_\tau)_{ij} \triangleq \frac{[U^\top (Kz + zK^\top + \rho^1 - \rho^0) U]_{ij}}{\sigma_i^2 + \sigma_j^2 + \varepsilon\tau},
  $$
  where $\tau > 0$ satisfies $1 = \tau \|Y_\tau\|_F$.
- **Discrepancies**:
  1. *Omitted $\varepsilon > 0$ and equal-mass range hypotheses*: Every column of $K \in \mathbb{R}^{n \times (n-1)}$ sums to zero, so $\sum_{i,j} \mathrm{div}(m)_{ij} = 0$ for every flux $m = (m^1, m^2)$ and $\sigma_n = 0$ in the full $n \times n$ SVD of $K$. Consequently, $\mathrm{div}$ does not have full row rank: if $\sum_{i,j} \rho^0_{ij} \neq \sum_{i,j} \rho^1_{ij}$ and $\varepsilon$ is smaller than the mass discrepancy, $\mathcal{C} = \varnothing$; furthermore, on the zero singular-value mode $(i, j) = (n, n)$, the denominator $\sigma_n^2 + \sigma_n^2 + \varepsilon\tau = \varepsilon\tau$ makes $\tau |(Y_\tau)_{nn}| = |[U^\top R U]_{nn}| / \varepsilon$ independent of $\tau$, so no $\tau > 0$ satisfies $\tau \|Y_\tau\|_F = 1$ when $|[U^\top R U]_{nn}| > \varepsilon$ (and $\varepsilon > 0$ is also required for division by $\varepsilon\tau$).
  2. *Matrix-dimension mismatch in the numerator of $Y_\tau$*: For a 2D flux $z = (z^1, z^2) \in \mathbb{R}^{(n-1)\times n} \times \mathbb{R}^{n \times (n-1)}$, the product $Kz + zK^\top$ is not dimensionally defined; the residual inside $U^\top (\cdots) U$ is $\mathrm{div}(z) + \rho^1 - \rho^0 = K z^1 + z^2 K^\top + \rho^1 - \rho^0 \in \mathbb{R}^{n \times n}$ (and similarly in Appendix C.3 Equation (48) on line 1584).
  3. *Omitted transpose on the second block row*: Because the stacked representation $z = [z^1; (z^2)^\top] \in \mathbb{R}^{2(n-1)\times n}$ transposes $z^2$ (Equation (16), line 655), subtracting $K^\top U [Y_\tau; Y_\tau^\top] U^\top$ from $[z^1; (z^2)^\top]$ gives $(z^2)^\top - K^\top U Y_\tau^\top U^\top = (z^2 - U Y_\tau U^\top K)^\top$, so the projection in $(z^1, z^2)$ coordinates is $(z^1 - K^\top U Y_\tau U^\top,\ z^2 - U Y_\tau U^\top K)$ rather than $(z^1 - K^\top U Y_\tau U^\top,\ z^2 - K^\top U Y_\tau^\top U^\top)$ (and in Appendix C.3 Equation (49) on line 1588, the dual variable $q \in \mathbb{R}^{n \times n}$ is a single matrix rather than a pair $(q^1, q^2)$).
- **Lean verification**: Amended in `exists_emdDiv_eq_of_sum_eq`, `condC3_emd_of_sum_eq`, `existsUnique_emdTau`, `emdProj_eq`, `emdProj_eq_of_sum_eq`, and `emdStack_emdProj_of_lt`, with a $2 \times 2$ unbalanced-mass counterexample disproving unguarded Lemma 3.2 (`emdConstraintSet 1 ρ₀ ρ₁ ε = ∅` and $\tau \|Y_\tau\|_F \ge 2$ for all $\tau > 0$) proved in `exists_counterexample_lemma_emd_unbalanced_no_tau` in `Papers/arxiv_2407_16998/TransportEMD.lean`.

## Source & Attribution

- **Title**: *Proximal Projection Method for Stable Linearly Constrained Optimization*
- **Author(s)**: Howard Heaton
- **Copyright**: Copyright © 2024 Howard Heaton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16998 (`arXiv:2407.16998v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, projection formulas, convergence theorems, application specializations, and formalization notes counterexamples of `arXiv:2407.16998v2` (`main-v2.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- **Formalized under standard Lean axioms**:
  - **Problem `(P)`, standing conditions `(C1)`–`(C5)`, Lemma A.1, and Proposition 1 (Sections 1 and 2, Appendix A)**: convex linearly constrained optimization problem $\min_x f(x)$ subject to $\|Ax - b\| \le \varepsilon$ (`constraintSet`, `IsProblemMinimizer`), Moreau–Yosida proximal and Euclidean projection operators (`proxOp`, `projConstraint`, `proxOp_charIndicator_eq_projConstraint`, `eq_projConstraint_iff_inner_nonpos`), standing conditions `(C1)`–`(C5)` (`CondC1`–`CondC5`), damped Gram matrix positive definiteness and SVD inverse (`gramShiftMat`, `posDef_gramShiftMat`, `transpose_mul_inv_gramShiftMat_eq_svd`), existence, uniqueness, and Remark 1 singular-value upper bound $0 < \tau_x \le \sigma_{\max}(A)^2 / (\|Ax - b\| - \varepsilon)$ for the dual scaling parameter (`existsUnique_tau_spec`, `tauParam`, `tauParam_pos`, `tauParam_mul_norm_eq_one`, `tauParam_le_opNorm_sq_div`, `tauParam_le_canonicalThinSVD_sq_div`), closed-form projection formula (`projConstraint_eq`), non-degenerate $2 \times 3$ projection witness (`exists_nontrivial_projection_witness`), and Appendix A Lemma A.1 counterexamples (`exists_counterexample_lemma_tau_missing_sub_b`, `exists_counterexample_lemma_tau_step4_ineq`).
  - **Algorithms 1 and 2, iteration (11), Douglas–Rachford splitting identification, and Theorem 1 (Section 2, Appendix A)**: general ($\varepsilon \ge 0$) and equality-constrained ($\varepsilon = 0$) Proximal Projection updates (`ppStepX`, `ppStepZ`, `ppIterZ`, `ppIterX`, `ppStepXZero`, `ppZeroIterZ`, `ppZeroIterX`), subdifferential maximal monotonicity and resolvent identifications (`objSubdiff`, `constrSubdiff`, `isMaximalMonotone_objSubdiff`, `isMaximalMonotone_constrSubdiff`, `resolvent_objSubdiff_eq_proxOp`, `resolvent_constrSubdiff_eq_projConstraint`), exact Douglas–Rachford fixed-point equivalence (`ppStepZ_eq_drOperator`, `ppIterZ_eq_iterate_drOperator`), first-order Fermat optimality via Rockafellar's relative-interior subdifferential sum rule (`isProblemMinimizer_iff_zero_mem_opAdd_subdiff`), solution and fixed-point existence (`exists_isProblemMinimizer`, `nonempty_fixedPoints_drOperator`), global iterate feasibility $\|Ax^k - b\| \le \varepsilon$ and convergence of $\{z^k\}$ and $\{x^k\}$ to an optimal solution (`ppIter_feasible`, `tendsto_ppIterZ_and_ppIterX`, `tendsto_ppZeroIterZ_and_ppZeroIterX`), nontrivial convergence witness (`exists_nontrivial_ppIter_convergence_witness`), and Condition `(C4)` divergence counterexample (`exists_counterexample_not_condC4_divergent`).
  - **Basis Pursuit (Section 3.1, Appendix C.1)**: $\ell_1$-minimization problem `(BP)` (`bpObj`, `condC1_bpObj`, `isCoercive_bpObj`), soft-thresholding proximal formula (`realSgn`, `shrinkScalar`, `shrinkVec`, `proxOp_bpObj_eq_shrinkVec`), and Algorithm 1 specialization and convergence (`ppBasisPursuitIterZ`, `ppBasisPursuitIterX`, `tendsto_ppBasisPursuit`).
  - **Stable Principal Component Pursuit (Section 3.2, Appendix C.2)**: nuclear-plus-$\ell_1$ problem `(SPCP)` (`matrixEntryL1`, `spcpObj`, `spcpConstraintSet`, `IsSpcpMinimizer`), singular value thresholding and matrix shrinkage proximal characterizations (`svt`, `svt_eq_svd`, `isMin_svt`, `shrinkMat`, `isMin_shrinkMat`), closed-form SPCP constraint projection of Lemma 3.1 (`spcpMu`, `spcpProjStep`, `spcpProjStep_eq_projConstraint`), repaired Algorithm 3 feasibility and convergence (`ppSpcpIterZ`, `ppSpcpIter`, `ppSpcpIter_feasible`, `tendsto_ppSpcpIter`), and counterexamples for Algorithm 3 Line 6 (`exists_counterexample_alg3_spcp_old_iterates`) and Appendix C.2 Equations (43a)–(43b) / Proximal Gradient equivalence (`ppSpcpIterZ_succ_eq`, `exists_counterexample_spcp_eq43_and_pg`).
  - **Discrete Optimal Transport / Earth Mover's Distance (Section 3.3, Appendix C.3)**: 2D finite-difference divergence, stacked flux matrix, and Frobenius adjoint (`EmdFlux`, `backwardDiffMat`, `emdDiv`, `emdStack`, `emdAdjoint`, `frobenius_inner_emdDiv`, `emdDiv_emdAdjoint`), equal-mass range theorem and Condition `(C3)` verification (`exists_emdDiv_eq_of_sum_eq`, `condC3_emd_of_sum_eq`), amended Lemma 3.2 SVD constraint projection (`emdPadSigma`, `emdYMat`, `existsUnique_emdTau`, `emdTau`, `emdProj`, `emdProj_eq`, `emdProj_eq_of_sum_eq`, `emdStack_emdProj_of_lt`), Algorithm 4 feasibility and convergence (`ppEmdIterZ`, `ppEmdIterM`, `ppEmdIterM_mem_emdConstraintSet`, `ppEmd_convergence`), and the $2 \times 2$ unbalanced-mass counterexample (`exists_counterexample_lemma_emd_unbalanced_no_tau`).
  - **Stable Matrix Completion (Section 3.4, Appendix C.4)**: sampling and complementary mask projections (`projMask`, `projMaskCompl`, `projMask_add_projMaskCompl`, `frobenius_inner_projMask_projMaskCompl`), `(SMC)` constraint set and optimality (`smcConstraintSet`, `IsSmcMinimizer`), closed-form projection of Lemma 3.3 (`smcProjStep`, `smcProjStep_eq_projConstraint`), and Algorithm 5 feasibility and convergence (`ppSmcIterZ`, `ppSmcIter`, `ppSmcIter_zero`, `ppSmcIter_feasible`, `tendsto_ppSmcIter`).
- **Numerical experiments**: Empirical timing tables and runtime convergence plots in Section 3 (Figures 1–7, Table 1, and uncompiled table fragments `results/*.tex`) are experimental benchmarks rather than mathematical theorem claims and lie outside the deductive scope.

## Module Mapping

| Source Section (`main-v2.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1 (Problem `(P)`), §2 (Conditions `(C1)`–`(C5)`, Proposition 1, Remarks 1–3), App. A (Lemma A.1) | Problem `(P)`, proximal/projection maps, `(C1)`–`(C5)`, damped Gram & SVD inverse, Lemma A.1, Proposition 1, Remark 1 bound, Lemma A.1 formalization notes witnesses | [`Projection.lean`](Papers/arxiv_2407_16998/Projection.lean) |
| §2 (Algorithms 1 & 2, iteration (11), Theorem 1), App. A (Proofs of Main Results) | Algorithms 1 & 2, Douglas–Rachford operator identification, Fermat optimality, solution existence, Theorem 1 convergence, `(C4)` divergence witness | [`Algorithm.lean`](Papers/arxiv_2407_16998/Algorithm.lean) |
| §3.3 (Earth Mover's Distance, Lemma 3.2, Algorithm 4), App. C.3 | Discrete divergence & adjoint, equal-mass range, amended Lemma 3.2 SVD projection, Algorithm 4 convergence, unbalanced-mass counterexample | [`TransportEMD.lean`](Papers/arxiv_2407_16998/TransportEMD.lean) |
| §3.1 (Problem `(BP)`, soft-thresholding), §3.2 (Problem `(SPCP)`, Lemma 3.1, Algorithm 3), §3.4 (Problem `(SMC)`, Lemma 3.3, Algorithm 5), App. C.2, App. C.4 | Basis Pursuit, SPCP (`svt`, `shrinkMat`, Lemma 3.1, Algorithm 3, Line 6 & Eq. (43) formalization notes), SMC (`projMask`, Lemma 3.3, Algorithm 5) | [`Applications.lean`](Papers/arxiv_2407_16998/Applications.lean) |
| Umbrella re-export | Re-exports `Projection`, `Algorithm`, `TransportEMD`, and `Applications` under `namespace Papers.arxiv_2407_16998` | [`Papers/arxiv_2407_16998.lean`](Papers/arxiv_2407_16998/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2407_16998
```
