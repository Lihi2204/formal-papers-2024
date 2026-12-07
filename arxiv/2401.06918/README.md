# H-CMRH: a novel inner product free hybrid Krylov method for large-scale inverse problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from `arXiv:2401.06918v2`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Nonzero initial guess $x_0 \neq 0$ in Section 4 (equations (22)–(23), Algorithm 3, Theorem 4.1 / equation (25), and Section 4.2)

#### Source location
- `main.tex` (`arXiv:2401.06918v2`), Section 4.1: equations (22)–(23), Algorithm 3 (H-CMRH), Theorem 4.1 and equation (25), and Section 4.2 (*Stopping Criterion*, first paragraph).

#### Formalization note
In Section 4.1, `main.tex` states the projected H-CMRH problem as $\min_{x \in \mathcal{K}_k} \| L_{k+1}^\dagger(b - Ax) \|^2 + \lambda_k^2 \| L_k^\dagger x \|^2$ (equation (22)), writes that this is equivalent to $y_{\lambda,k} = \arg\min_{y \in \mathbb{R}^k} \| \beta e_1 - H_{k+1,k} y \|^2 + \lambda_k^2 \|y\|^2$ (equation (23)) with $x_k = x_0 + L_k y_{\lambda,k}$ (Algorithm 3), states Theorem 4.1 (equation (25)) for iterates "beginning with the same initial residual $r_0$" while assuming $x_k^G, x_k^C \in \mathcal{K}_k$ and $Ax - b \in \mathcal{K}_{k+1}$ in the proof, and later writes in Section 4.2: *"Assuming $x_0 = 0$, without loss of generality..."*.

Unlike standard CMRH in Section 2—where the objective $\|b - Ax\|$ is invariant under rewriting $x = x_0 + L_k y$ and $r_0 = b - A x_0$—the Tikhonov penalty $\lambda^2 \|x\|^2$ in equations (21) and (22) is not invariant under translation by $x_0$. When $x_0 \neq 0$:
1. $x_0 + L_k y$ need not lie in $\mathcal{K}_k = \operatorname{range}(L_k)$, and even when it does, $L_k^\dagger(x_0 + L_k y) = L_k^\dagger x_0 + y \neq y$, so equation (22) does not reduce to equation (23).
2. Theorem 4.1 (equation (25)) does not hold as stated for general $x_0 \neq 0$.

#### Counterexample
In `Papers/arxiv_2401_06918/Errata.lean` (`Papers.arxiv_2401_06918.exists_hcmrh_nonzero_initial_guess_counterexample`), taking $n = 2$, $k = 1$,
$$A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \quad x_0 = \begin{bmatrix} 10 \\ 0 \end{bmatrix}, \quad b = \begin{bmatrix} 1 \\ 10 \end{bmatrix}, \quad r_0 = b - Ax_0 = \begin{bmatrix} 1 \\ 0 \end{bmatrix}, \quad \lambda = 1,$$
gives unpivoted Hessenberg and Arnoldi decompositions with $L_2 = Q_2 = I_2$, $\beta = 1$, $H_{2,1} = H_{2,1}^A = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$, and $\kappa(\overline{L}_2) = 1$. Evaluating at $y = [-4]$ ($x_G = x_0 + L_1 y = [6, 0]^T$):
- $\| L_2^\dagger (b - A x_G) \|^2 + \lambda^2 \| L_1^\dagger x_G \|^2 = (1^2 + 4^2) + 6^2 = 53 \neq 33 = (1^2 + 4^2) + (-4)^2 = \| e_1 - H_{2,1} y \|^2 + \| y \|^2$, so equations (22) and (23) do not agree.
- The H-CMRH iterate from Algorithm 3 gives $y_{\lambda,1} = [0]$, hence $x_1^C = x_0 = [10, 0]^T$ and $\| hr(x_1^C) \|^2 = 1 + 100 = 101$, whereas $\| hr(x_G) \|^2 = 53$, so $\kappa(\overline{L}_2) \| hr(x_G) \| = \sqrt{53} < \sqrt{101} = \| hr(x_1^C) \|$.

#### Formalized resolution
- The Section 4.1 objective reduction (`Papers.arxiv_2401_06918.norm_pinv_hybridResidual_sq_eq`) and H-CMRH / Hybrid GMRES residual sandwich (`Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_sandwich_of_isLeast`, `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich`) are formalized explicitly under $x_0 = 0$.
- The arbitrary-$x_0$ affine-shifted Tikhonov formulation minimizing $\|b - Ax\|^2 + \lambda^2 \|x - x_0\|^2$ (`hr_{x_0}(x) = [r_0; 0] - [A; \lambda I](x - x_0)`) is also formalized unconditionally for all $x_0$ (`Papers.arxiv_2401_06918.norm_pinv_hybridResidual_shifted_sq_eq`, `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich_shifted`), where Algorithm 3's update $x_k = x_0 + L_k y_{\lambda,k}$ restores exact equivalence with equation (23) and the $\kappa(\overline{L}_{k+1})$ residual bound.

## Source & Attribution

- **Title**: *H-CMRH: a novel inner product free hybrid Krylov method for large-scale inverse problems*
- **Authors**: Ariana N. Brown, Malena Sabaté Landman, James G. Nagy
- **Copyright**: Copyright © 2024 the author(s)
- **Source**: https://arxiv.org/abs/2401.06918v2 (`arXiv:2401.06918v2`, submitted 2024-01-12, updated 2024-11-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_06918/` and `Papers/arxiv_2401_06918.lean`, along with `README.md`, are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, propositions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical theorems, propositions, variational reductions, SVD closed forms, and stopping-criterion identities in **Section 2** (Hessenberg process, CMRH, Arnoldi–Hessenberg similarity Proposition 2.1, CMRH–GMRES residual sandwich Theorem 2.2 / equation (17)) and **Section 4** (H-CMRH Tikhonov projection, block matrix $\overline{L}_{k+1}$ in equation (24), H-CMRH–Hybrid GMRES residual sandwich Theorem 4.1 / equation (25), optimal parameter SVD forms equations (27)–(31), GCV closed form equations (32)–(33), and stopping criterion $\hat{G}(k)$ equations (34)–(38)), plus the algebraic definitions from **Section 3** (`Papers.arxiv_2401_06918.spectraBlurMatrix`, `Papers.arxiv_2401_06918.spectralFilteredVec`) and **Section 5** (`Papers.arxiv_2401_06918.noiseLevel`).
  - Note on initial guess $x_0$ in Section 4: the unshifted Tikhonov projection equivalence and Theorem 4.1 residual sandwich require $x_0 = 0$, and are formalized both explicitly for $x_0 = 0$ and in the affine-shifted formulation penalizing $\|x - x_0\|^2$ for arbitrary $x_0$ (see `## Formalization Notes` and `Papers/arxiv_2401_06918/Errata.lean` for a concrete `Fin 2` counterexample when $x_0 \neq 0$).
- **Omitted**: Empirical MATLAB numerical experiments, figures, and simulated low-precision floating-point studies in Sections 3 and 5 are not computationally reproduced.

## Module Organization

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2401_06918/CMRH.lean` | Krylov LU-to-Hessenberg shift (equations (4)–(8)), Algorithms 1–2, `cmrhIterate`, Proposition 2.1 (`H = R_{k+1}⁻¹ H^A R_k`), CMRH–GMRES residual sandwich (Theorem 2.2, equation (17)) |
| Section 4.1 | `Papers/arxiv_2401_06918/HybridCMRH.lean` | Augmented Tikhonov system (equations (21)–(23)), `hcmrhIterate`, `hessenbergBlockDiag` (equation (24)), H-CMRH variational equivalence and Theorem 4.1 / equation (25) (`x₀ = 0` and affine-shifted arbitrary `x₀`) |
| Sections 4.2, 3, 5 | `Papers/arxiv_2401_06918/RegParamAndStopping.lean` | Optimal `λ` SVD reductions (equations (27)–(31)), `gcvFunc` SVD closed form (equations (32)–(33)), `hcmrhRegOp` (`A_k†`), exact trace formula, `gcvHat` (`Ĝ(k)`, equations (34)–(37)), guarded stopping rule (equation (38)), `spectralFilteredVec` (equations (19)–(20)), `spectraBlurMatrix` (equation (18)), `noiseLevel` |
| Concrete Witnesses | `Papers/arxiv_2401_06918/Witnesses.lean` | `Fin 3` (`k = 1`) joint non-vacuity witness with nontrivial row pivoting (`σ ≠ 1`) and `1 < κ(R₂)` |
| Formalization notes | `Papers/arxiv_2401_06918/Errata.lean` | Concrete `Fin 2` counterexample when `x₀ ≠ 0` in Section 4.1 (equations (22)–(25)) |
| Umbrella | `Papers/arxiv_2401_06918.lean` | Re-exports all modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2401_06918'
```
