# Unrestricted Modified Third-Order Jacobsthal Quaternions (`arXiv:2409.18975v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled source `modified.quaternions.tex` (`arXiv:2409.18975v1`).

### 1. Special Cases at `b = c = -n` (Section 2, lines 156–158)

- **Source text (`modified.quaternions.tex`, lines 156–158)**: Following Definition 2.1 ($\mathcal{QK}_n^{(a,b,c)} = K_n^{(3)} + K_{n+a}^{(3)}\mathbf{i} + K_{n+b}^{(3)}\mathbf{j} + K_{n+c}^{(3)}\mathbf{k}$), the text states that setting $a = b = c = -n$ yields $\mathcal{QK}_n^{(-n,-n,-n)} = K_n^{(3)}$, setting $b = c = -n$ yields $\mathcal{QK}_n^{(a,-n,-n)} = K_n^{(3)} + K_{n+a}^{(3)}\mathbf{i}$, and setting $a = 1, b = c = -n$ yields $\mathcal{QK}_n^{(1,-n,-n)} = K_n^{(3)} + K_{n+1}^{(3)}\mathbf{i}$.
- **Note**: Because the initial value of the modified third-order Jacobsthal sequence is $K_0^{(3)} = 2^0 + M_0 = 1 + 2 = 3 \neq 0$ (line 133), substituting $n + (-n) = 0$ produces $K_0^{(3)} = 3$ rather than $0$ in the corresponding imaginary components.
- **Counterexample**: At $n = 1, a = b = c = -1$, $\mathcal{QK}_1^{(-1,-1,-1)} = 1 + 3\mathbf{i} + 3\mathbf{j} + 3\mathbf{k} \neq 1 = K_1^{(3)}$ (`erratum_special_case_neg_self_ne` in `Papers/arxiv_2409_18975/ErrataCounterexamples.lean`).
- **Amended statements**: `unrestrictedModJacobsthalQuat_neg_self`, `unrestrictedModJacobsthalQuat_neg_bc`, and `unrestrictedModJacobsthalQuat_one_neg_bc` in `Papers/arxiv_2409_18975/Identities.lean` establish the exact identities with $+ 3\mathbf{i} + 3\mathbf{j} + 3\mathbf{k}$ and $+ 3\mathbf{j} + 3\mathbf{k}$.

### 2. Norm Formula Coefficient of $M_{n-1}$ (Section 2, Theorem 2.5, line 243)

- **Source text (`modified.quaternions.tex`, lines 241–244)**: Theorem 2.5 states
  $$Nr(\mathcal{QK}_n^{(a,b,c)}) = 2^{2n} Nr(\Theta) + 2^{n+1} M_n (1 + 2^a X_{a+1} + 2^b X_{b+1} + 2^c X_{c+1}) - 2^{n+1} M_{n-1} (1 + 2^a X_a + 2^b X_b + 2^c X_c) + M_{2n} + M_{2(n+a)} + M_{2(n+b)} + M_{2(n+c)} + 8.$$
- **Note**: In the proof step (line 254), the cross-term coefficient is $2^{n+1}(M_n + 2^a M_{n+a} + 2^b M_{n+b} + 2^c M_{n+c})$. Since $M_n = X_1 M_n - X_0 M_{n-1}$ with $X_1 = 1$ and $X_0 = 0$ (line 359), the $M_n$ term contributes $1 \cdot M_n - 0 \cdot M_{n-1}$ rather than $1 \cdot M_n - 1 \cdot M_{n-1}$. The printed formula therefore includes a spurious leading $1 +$ inside the $M_{n-1}$ factor.
- **Counterexample**: At $(a, b, c, n) = (1, 2, 3, 0)$, $\mathcal{QK}_0^{(1,2,3)} = 3 + \mathbf{i} + 3\mathbf{j} + 10\mathbf{k}$ has norm $3^2 + 1^2 + 3^2 + 10^2 = 119$, whereas the printed right-hand side evaluates to $121$ (`erratum_normSq_thm_ne` in `Papers/arxiv_2409_18975/ErrataCounterexamples.lean`).
- **Formalized statement**: `normSq_unrestrictedModJacobsthalQuat` in `Papers/arxiv_2409_18975/Identities.lean` proves the exact norm formula with factor $(2^a X_a + 2^b X_b + 2^c X_c)$ multiplying $2^{n+1} M_{n-1}$.

### 3. Initial Matrix Factor in Theorem 2.10 (Section 2, Theorem 2.10, line 379)

- **Source text (`modified.quaternions.tex`, lines 379–386)**: Theorem 2.10 states $\mathbf{J}_n(\mathcal{QK}) = \mathbf{J}_0(\mathcal{QM}) \cdot A^n$ for all $n \ge 0$, where $A = \begin{bmatrix} 1 & 1 & 2 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}$.
- **Note**: At $n = 0$ (as noted in the proof on line 389), $A^0 = I_3$, so the identity requires the initial factor $\mathbf{J}_0(\mathcal{QK})$ rather than $\mathbf{J}_0(\mathcal{QM})$.
- **Counterexample**: At $(a, b, c, n) = (1, 2, 3, 0)$, the $(1,1)$ entry of $\mathbf{J}_0(\mathcal{QK})$ has real part $K_3^{(3)} = 10$, whereas the $(1,1)$ entry of $\mathbf{J}_0(\mathcal{QM}) \cdot A^0$ has real part $M_3 = 2 \neq 10$ (`erratum_matrix_thm_ne` in `Papers/arxiv_2409_18975/ErrataCounterexamples.lean`).
- **Formalized statement**: `jacobsthalQuatMatrix_eq_zero_mul_pow` in `Papers/arxiv_2409_18975/GeneratingAndMatrix.lean` proves $\mathbf{J}_n(\mathcal{QK}) = \mathbf{J}_0(\mathcal{QK}) \cdot A^n$ for all $n \in \mathbb{N}$.

### 4. Appendix Norm Formula at `(a, b, c) = (1, 2, 3)` (Section 3, line 441)

- **Source text (`modified.quaternions.tex`, lines 440–442)**: Specializing Theorem 2.5 to $(a, b, c) = (1, 2, 3)$, the Appendix writes $+ 2^{n+1} M_{n-1}$ in $Nr(\mathcal{QK}_n^{(1,2,3)})$.
- **Note**: Inheriting the spurious leading $1 +$ from Theorem 2.5 gives $-(1 + 2 X_1 + 4 X_2 + 8 X_3) = -(1 + 2 - 4 + 0) = +1$ instead of $-(2 X_1 + 4 X_2 + 8 X_3) = +2$, so the exact coefficient of $2^{n+1} M_{n-1}$ is $+2$ rather than $+1$.
- **Counterexample**: At $n = 0$, $Nr(\mathcal{QK}_0^{(1,2,3)}) = 119 \neq 121$ (`erratum_appendix_normSq_ne` in `Papers/arxiv_2409_18975/ErrataCounterexamples.lean`).
- **Formalized statement**: `normSq_modJacobsthalQuat` in `Papers/arxiv_2409_18975/GeneratingAndMatrix.lean` proves the exact norm formula with $+ 2 \cdot 2^{n+1} M_{n-1}$.

## Source & Attribution

- **Title**: *Unrestricted modified third-order Jacobsthal quaternions*
- **Author(s)**: Gamaliel Morales
- **Copyright**: Copyright © 2024 Gamaliel Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18975 (`arXiv:2409.18975v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, identities, and theorems in Sections 1–3 of `arXiv:2409.18975v1` (`modified.quaternions.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Carriers**: Real Hamilton quaternions `ℍ[ℝ]` (`Quaternion ℝ`) and complexified quaternions `ℍ[ℂ]` (`Quaternion ℂ`) from Mathlib, connected via the canonical coordinatewise ring homomorphism `realToComplexQuat : ℍ[ℝ] →+* ℍ[ℂ]`, together with `Matrix (Fin 3) (Fin 3) ℍ[ℝ]` for matrix generators and `PowerSeries ℍ[ℂ]` / complex `HasSum` series for generating functions.
- **Statement discrepancies**: Four printed algebraic typos in `arXiv:2409.18975v1` (the `b = c = -n` special cases in Section 2, the `M_{n-1}` coefficient in Theorem 2.5 and its Appendix specialization, and `\mathbf{J}_0(\mathcal{QM})` vs `\mathbf{J}_0(\mathcal{QK})` in Theorem 2.10) are documented with explicit Lean disproofs and proved in their exact amended forms; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`modified.quaternions.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (lines 91–146) | `Papers/arxiv_2409_18975/Basic.lean` | `quatI`, `quatJ`, `quatK`, `mul_star_eq_sum_sq`, `omega1`, `omega2`, `modJacobsthalPeriod`, `modJacobsthalAux`, `thirdOrderJacobsthal`, `modThirdOrderJacobsthal` |
| Section 2: Definition 2.1, Theorems 2.2–2.5 & 2.8 (lines 147–265, 317–364) | `Papers/arxiv_2409_18975/Identities.lean` | `unrestrictedModJacobsthalQuat`, `thetaQuat`, `phi1Quat`, `phi2Quat`, `unrestrictedModJacobsthalQuat_add_three`, `unrestrictedModJacobsthalQuat_linear_rec`, `unrestrictedModJacobsthalQuat_binet`, `unrestrictedModJacobsthalQuat_neg`, `normSq_unrestrictedModJacobsthalQuat`, `cassini_unrestrictedModJacobsthalQuat` |
| Section 2: Theorems 2.6–2.7, Definition 2.9, Theorem 2.10 & Section 3: Appendix (lines 266–315, 365–452) | `Papers/arxiv_2409_18975/GeneratingAndMatrix.lean` | `sum_unrestrictedModJacobsthalQuat`, `sum_unrestrictedModJacobsthalQuat_real`, `unrestrictedModJacobsthalSeries_mul`, `hasSum_unrestrictedModJacobsthalQuat`, `jacobsthalQuatMatrix`, `jacobsthalGenMatrix`, `jacobsthalQuatMatrix_eq_zero_mul_pow`, `modJacobsthalQuat`, `normSq_modJacobsthalQuat` |
| Source discrepancy counterexamples | `Papers/arxiv_2409_18975/ErrataCounterexamples.lean` | `erratum_special_case_neg_self_ne`, `erratum_normSq_thm_ne`, `erratum_matrix_thm_ne`, `erratum_appendix_normSq_ne` |
| Root umbrella module | `Papers/arxiv_2409_18975.lean` | Re-exports all modules above |
