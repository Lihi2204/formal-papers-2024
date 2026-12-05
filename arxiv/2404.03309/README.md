# Formalization of `arxiv-2404.03309`: Optimistic Online Non-stochastic Control via FTRL

**Title**: *Optimistic Online Non-stochastic Control via FTRL*
**Authors**: Naram Mhaisen, George Iosifidis
**Source**: `main.tex` (`arXiv:2404.03309v2`)
**Umbrella module**: `Papers.arxiv_2404_03309` (`Papers/arxiv_2404_03309.lean`)

## Formalization Notes

### Disturbance time index in the stage gradient $G_t^{(i)}$ (Section IV)

In Section IV (*Online control with Optimistic FTRL*) of `arXiv:2404.03309v2`, for $i \ge 1$ the separable stage cost component is defined as
$$f_t^{(i)}(M) = \langle \vec{\alpha}_t, \vec{\psi}_t^{i-1}(M) \rangle,$$
where the state-transition map is
$$\vec{\psi}_{t+1}^i(M) = A^i\bigl(B M \overline{\vec{w}}_{t-i-1} + \vec{w}_{t-i}\bigr), \qquad\text{so}\qquad \vec{\psi}_t^{i-1}(M) = A^{i-1}\bigl(B M \overline{\vec{w}}_{t-i-1} + \vec{w}_{t-i}\bigr),$$
with stacked disturbance vector $\overline{\vec{w}}_{t-i-1} \doteq (\vec{w}_{t-i-1}, \dots, \vec{w}_{t-i-p})$ (as introduced in Section III for the DAC state unrolling and action representation). Differentiating $f_t^{(i)}(M)$ with respect to $M \in \mathbb{R}^{d_u \times (d_x p)}$ gives
$$\nabla_M f_t^{(i)}(M) = B^\top (A^{i-1})^\top \vec{\alpha}_t \overline{\vec{w}}_{t-i-1}^\top \qquad (i \ge 1),$$
with stacked disturbance index $t - i - 1$. The displayed formula for $G_t^{(i)} = \nabla_M f_t^{(i)}(M)$ in Section IV instead prints
$$G_t^{(i)} = B^\top (A^{i-1})^\top \vec{\alpha}_t \overline{\vec{w}}_{t-i-2}^\top \qquad (i \ge 1),$$
which shifts the disturbance vector back by one additional time step to $t - i - 2$.

All downstream Frobenius norm bounds and policy regret bounds (Theorem 1) remain valid without modification because $\|\overline{\vec{w}}_\tau\| \le p w$ holds uniformly for all $\tau \in \mathbb{Z}$. However, implementing `OptFTRL-C` (Algorithm 1) requires the exact gradient $\nabla_M f_t^{(i)}(M)$ with index $t - i - 1$ so that the affine identity $f_t^{(i)}(M) - f_t^{(i)}(M') = \langle G_t^{(i)}, M - M' \rangle_F$ holds in the OCO-M to OCO-D regret reduction.

This off-by-one shift is witnessed on a one-dimensional LTI system ($d_x = d_u = p = 1$) with $A = \frac{1}{2} I_1$, $B = I_1$, disturbances $\vec{w}_\tau = 0$ for $\tau < 1$ and $\vec{w}_\tau = (1)$ for $\tau \ge 1$, cost parameters $\vec{\alpha}_t = (1)$ and $\vec{\beta}_t = 0$, and DAC matrices $M = I_1$ and $M' = 0$. All standing assumptions hold ($\vec{w}_\tau = 0$ for $\tau < 1$ and $\|A\|_{\mathrm{op}} = \frac{1}{2} \le 1 - \frac{1}{2}$). At $t = 3$ and $i = 1$, the true separable component is $f_3^{(1)}(M) = \langle (1), A^0 B M \overline{\vec{w}}_1 + A^0 \vec{w}_2 \rangle = M_{0,0} + 1$, giving $f_3^{(1)}(I_1) - f_3^{(1)}(0) = 1$, whereas evaluating $\overline{\vec{w}}_{3 - 1 - 2} = \overline{\vec{w}}_0 = 0$ yields a zero gradient matrix with inner product $0 \ne 1$. This is formalized in `Papers.arxiv_2404_03309.nscStageCost_sub_ne_inner_printed_grad` (`Papers/arxiv_2404_03309/MainTheorem.lean`):

```lean
theorem nscStageCost_sub_ne_inner_printed_grad :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let w : ℤ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ if τ < 1 then 0 else e
    let α : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e
    let β : ℤ → EuclideanSpace ℝ (Fin 1) := 0
    let M : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let printedGrad : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ :=
      outerProdMatrix
        ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ((Bᵀ * (A ^ 0)ᵀ) *ᵥ (α 3).ofLp))
        (stackedDisturbance w 1 (3 - 1 - 2))
    (∀ τ : ℤ, τ < 1 → w τ = 0) ∧
    l2OpNorm A ≤ 1 - (1 / 2 : ℝ) ∧
    nscStageCost A B w α β 1 3 1 M - nscStageCost A B w α β 1 3 1 0 ≠
      ⟪printedGrad, M - 0⟫_ℝ
```

Accordingly, `Papers.arxiv_2404_03309.nscStageGrad` (`Papers/arxiv_2404_03309/Dynamics.lean`) defines $G_t^{(i'+1)} = B^\top (A^{i'})^\top \vec{\alpha}_t \overline{\vec{w}}_{t - i' - 2}^\top$, which for $i = i' + 1 \ge 1$ uses the exact disturbance index $t - i' - 2 = t - i - 1$. The theorem `Papers.arxiv_2404_03309.nscStageCost_sub_eq_inner_grad` (`Papers/arxiv_2404_03309/Dynamics.lean`) verifies the exact affine identity
$$f_t^{(i)}(M) - f_t^{(i)}(M') = \langle \mathrm{nscStageGrad}\ A\ B\ w\ \alpha\ \beta\ p\ t\ i,\ M - M' \rangle_F$$
unconditionally for all $d_x, d_u, p, i \in \mathbb{N}$, $t \in \mathbb{Z}$, and matrices $A, B, M, M'$.

## Source & Attribution

- **Title**: *Optimistic Online Non-stochastic Control via FTRL*
- **Authors / Creators**: Naram Mhaisen and George Iosifidis
- **Copyright**: Copyright © 2024 Naram Mhaisen and George Iosifidis (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2404.03309](https://arxiv.org/abs/2404.03309) (`arXiv:2404.03309v2`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2404_03309/` (`Papers/arxiv_2404_03309.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors is implied.

## Scope

- **Mathematical scope**: Following Section III of `arXiv:2404.03309v2`—where general convex stage costs are upper-bounded in regret via subgradient linearization—the formalization models linear stage costs $c_t(\vec{x}, \vec{u}) = \langle \vec{\alpha}_t, \vec{x} \rangle + \langle \vec{\beta}_t, \vec{u} \rangle$ on `EuclideanSpace ℝ` and real matrices under Frobenius and Euclidean $\ell^2$ operator norms. All formal theorems, lemmas, algorithms, and corollaries of the paper are proved under standard Lean axioms (`Lemma 1`, `Lemma 2`, `Theorem 2`, `Algorithm 1`, `Theorem 1`, prediction-commensurate $O(1)$ and $O(m\sqrt{T})$ corollaries, memory-commensurate $d = 0$ specialization, and the analytical Section V two-dimensional gradient bound and joint hypothesis consistency witness). The numerical trajectory plots in Figures 2a–2c of Section V are empirical simulations rather than formal theorems and lie outside the theorem scope.
- **Formalization notes**: A disturbance-index discrepancy in the stage-gradient formula $G_t^{(i)}$ of Section IV of `arXiv:2404.03309v2` is documented, with a compiling Lean counterexample and exact repaired gradient theorem, in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2404_03309/Equivalence.lean` | Separable OCO-M to OCO-D reduction (`Papers.arxiv_2404_03309.forwardOcoCost`, Lemma 2), rank-one outer-product Frobenius identities (`Papers.arxiv_2404_03309.outerProdMatrix`), and finite geometric series upper bounds |
| `Papers/arxiv_2404_03309/Dynamics.lean` | LTI state dynamics, Disturbance Action Control (DAC) policies (`Papers.arxiv_2404_03309.dacAction`, `Papers.arxiv_2404_03309.dacLtiState`), $d$-step counterfactual state truncation (`Papers.arxiv_2404_03309.truncatedDacState`, Lemma 1), exact stage gradients (`Papers.arxiv_2404_03309.nscStageGrad`), Frobenius norm bounds, and hybrid hint matrix (`Papers.arxiv_2404_03309.nscHintMatrix`) |
| `Papers/arxiv_2404_03309/DelayedFTRL.lean` | Euclidean-ball `OptFTRL` projection operator (`Papers.arxiv_2404_03309.optFtrlMinimizer`), adaptive regularization schedule (`Papers.arxiv_2404_03309.optFtrlRegParam`), `OptFTRL-C` iterates (`Papers.arxiv_2404_03309.optFtrlIter`), and delayed optimistic FTRL regret bound (`Papers.arxiv_2404_03309.delayed_oftrl_regret_bound`, Theorem 2) |
| `Papers/arxiv_2404_03309/MainTheorem.lean` | `OptFTRL-C` controller (`Papers.arxiv_2404_03309.optFtrlControlPolicy`, Algorithm 1), policy regret bounds (`Papers.arxiv_2404_03309.optFtrlControl_regret_bound`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_sqrt`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_of_lipschitzWith`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_untruncated`, Theorem 1), prediction- and memory-commensurate corollaries, Section V gradient bound & non-vacuity witness, and stage-gradient counterexample |
| `Papers/arxiv_2404_03309.lean` | Public umbrella module re-exporting all four paper modules |

## Source Correspondence

| Source item (`arXiv:2404.03309v2`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| LTI dynamics (Section I), DAC action & unrolled state (Section III) | `Papers.arxiv_2404_03309.stackedDisturbance`, `Papers.arxiv_2404_03309.dacAction`, `Papers.arxiv_2404_03309.ltiState`, `Papers.arxiv_2404_03309.dacLtiState`, `Papers.arxiv_2404_03309.dacLtiState_eq_sum` | `Dynamics.lean` |
| Assumption 1 (intrinsic stability, Section III) | `Papers.arxiv_2404_03309.l2OpNorm`, `Papers.arxiv_2404_03309.l2OpNorm_pow_le`, `Papers.arxiv_2404_03309.l2OpNorm_le_frobeniusNorm` | `Dynamics.lean` |
| Assumption 2 (linear stage cost, Section III) & policy regret (Section I) | `Papers.arxiv_2404_03309.nscLinearCost`, `Papers.arxiv_2404_03309.norm_le_of_lipschitzWith_nscLinearCost`, `Papers.arxiv_2404_03309.nscPolicyRegret` | `Dynamics.lean`, `MainTheorem.lean` |
| Forward OCO-D cost & Lemma 2 (OCO-M to OCO-D equivalence, Section IV-B) | `Papers.arxiv_2404_03309.forwardOcoCost`, `Papers.arxiv_2404_03309.forwardOcoCost_history_iff`, `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum`, `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat`, `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_const`, `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat_const` | `Equivalence.lean` |
| Separable stage costs & state/action transition maps (Section IV) | `Papers.arxiv_2404_03309.nscStateTrans`, `Papers.arxiv_2404_03309.nscActionTrans`, `Papers.arxiv_2404_03309.nscStageCost`, `Papers.arxiv_2404_03309.nscStageCost_eq_zero_of_le` | `Dynamics.lean` |
| Stage gradients (repaired), gradient norm bounds & partial prediction error (Section IV) | `Papers.arxiv_2404_03309.nscStageGrad`, `Papers.arxiv_2404_03309.nscStageCost_sub_eq_inner_grad`, `Papers.arxiv_2404_03309.norm_nscStageGrad_zero_le`, `Papers.arxiv_2404_03309.norm_nscStageGrad_succ_le`, `Papers.arxiv_2404_03309.partialPredError`, `Papers.arxiv_2404_03309.nscStageCost_sub_ne_inner_printed_grad` | `Dynamics.lean`, `MainTheorem.lean` |
| Hybrid hint matrix, update step, adaptive regularization & Algorithm 1 (`OptFTRL-C`, Section IV) | `Papers.arxiv_2404_03309.nscForwardGrad`, `Papers.arxiv_2404_03309.nscHintMatrix`, `Papers.arxiv_2404_03309.norm_sum_forwardGrad_sub_hintMatrix_le`, `Papers.arxiv_2404_03309.optFtrlMinimizer`, `Papers.arxiv_2404_03309.optFtrlRegParam`, `Papers.arxiv_2404_03309.optFtrlIter`, `Papers.arxiv_2404_03309.optFtrlControlPolicy`, `Papers.arxiv_2404_03309.optFtrlControlAction`, `Papers.arxiv_2404_03309.optFtrlControlPolicy_mem_closedBall`, `Papers.arxiv_2404_03309.optFtrlControlPolicy_isMinOn` | `Dynamics.lean`, `DelayedFTRL.lean`, `MainTheorem.lean` |
| Lemma 1 (counterfactual state truncation & cost approximation, Section IV-A) | `Papers.arxiv_2404_03309.truncatedDacState`, `Papers.arxiv_2404_03309.norm_dacLtiState_sub_truncatedDacState_le_pow`, `Papers.arxiv_2404_03309.norm_dacLtiState_sub_truncatedDacState_le`, `Papers.arxiv_2404_03309.approx_cost_sum_le`, `Papers.arxiv_2404_03309.approx_cost_sum_le_of_lipschitzWith` | `Dynamics.lean` |
| Theorem 2 (delayed optimistic FTRL regret bound, citing Flaspohler et al. 2021, Thm. 11, Section IV-B) | `Papers.arxiv_2404_03309.optFtrlMinimizer_strong_convex_le`, `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound`, `Papers.arxiv_2404_03309.delayed_oftrl_regret_bound_l2` | `DelayedFTRL.lean` |
| Theorem 1 (policy regret bound of `OptFTRL-C`, Section IV) | `Papers.arxiv_2404_03309.optFtrlControl_regret_bound`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_sqrt`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_of_lipschitzWith`, `Papers.arxiv_2404_03309.optFtrlControl_regret_bound_untruncated` | `MainTheorem.lean` |
| Section IV discussion (prediction-commensurate & memory-commensurate bounds) | `Papers.arxiv_2404_03309.optFtrlControl_regret_exact_predictions`, `Papers.arxiv_2404_03309.sum_partialPredError_le_worst_case`, `Papers.arxiv_2404_03309.optFtrlControl_regret_worst_case`, `Papers.arxiv_2404_03309.optFtrlControl_regret_stateless` | `MainTheorem.lean` |
| Section V (two-dimensional numerical example gradient bound & parameter regime) | `Papers.arxiv_2404_03309.section5MatrixA`, `Papers.arxiv_2404_03309.section5MatrixB`, `Papers.arxiv_2404_03309.section5_forwardGrad_norm_le`, `Papers.arxiv_2404_03309.section5_regime_non_vacuous` | `MainTheorem.lean` |
