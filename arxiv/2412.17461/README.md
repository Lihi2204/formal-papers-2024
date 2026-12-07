# Heterogeneous Carrying Capacities and Global Extinction in Metapopulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Jakub Hesoun and Petr Stehlík, *Heterogeneous carrying capacities and global extinction in metapopulations*, [`arXiv:2412.17461v1`](https://arxiv.org/abs/2412.17461) (dated 2024-12-23).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies found while formalizing Jakub Hesoun and Petr Stehlík, *Heterogeneous carrying capacities and global extinction in metapopulations*, `arXiv:2412.17461v1` (`paper.tex`).

### 1. Theorem 9 and Eq. (14): Printed Upper Bound $U(a, k_1, k_2)$

* **Source location**: Section 4 of `arXiv:2412.17461v1` (`paper.tex`, lines 453–464).
* **Printed statement**: Theorem 9 introduces
  $$U_{\mathrm{printed}}(a, k_1, k_2) = \frac{2(a k_1 - k_2)(k_1 - k_2)\left((a + 1)\left(a - \frac{1}{2}\right)(a - 2) - (1 - a(1 - a))^{3/2}\right)}{(1 - a) k_2^2}$$
  and assumes $L(a, k_1, k_2) < \lambda_1 / \lambda_2 < U_{\mathrm{printed}}(a, k_1, k_2)$ alongside $a \in (0, 1)$, $0 < k_2 < a k_1$, $D, \lambda_1, \lambda_2 > 0$, and $\max\{\lambda_1, \lambda_2\} < 3 D / (a^2 - a + 1)$.
* **Note**: Two differences appear relative to the bound produced by the $\Omega_2$ exclusion proof:
  1. **Reversed numerator sign**: For every $a \in \mathbb{R}$, the polynomial identity
     $$\left((a + 1)\left(a - \frac{1}{2}\right)(a - 2)\right)^2 - (1 + a(a - 1))^3 = -\frac{27}{4} a^2 (1 - a)^2$$
     holds (`Papers.arxiv_2412_17461.allee_P_sq_sub_Q_cube`), so $|(a + 1)(a - 1/2)(a - 2)| < (1 - a(1 - a))^{3/2}$ on $a \in (0, 1)$. Consequently, the printed numerator factor $(a + 1)(a - 1/2)(a - 2) - (1 - a(1 - a))^{3/2}$ is strictly negative for all $a \in (0, 1)$, giving $U_{\mathrm{printed}}(a, k_1, k_2) < 0 < L(a, k_1, k_2)$ whenever $0 < k_2 < a k_1$.
  2. **Missing square in denominator**: The denominator carries $(1 - a) k_2^2$ instead of $(1 - a)^2 k_2^2$ (as seen from $\gamma(-f_a(a/\gamma)) = a(a/\gamma - 1)(a/\gamma - a)/\gamma$ with $(1 - a)^2$ in the denominator, and when specializing to $a = 1/2$ in Eq. (2)).
* **Formalized disproof (`Papers/arxiv_2412_17461/GeneralAllee.lean`)**:
  * `Papers.arxiv_2412_17461.alleeUpperBoundPaper_lt_zero` proves `alleeUpperBoundPaper a k₁ k₂ < 0` for all $a \in (0, 1)$ and $0 < k_2 < a k_1$.
  * `Papers.arxiv_2412_17461.alleeLowerBound_pos` proves `0 < alleeLowerBound a k₁ k₂` under the same hypotheses.
  * `Papers.arxiv_2412_17461.not_exists_params_ineq_paper` proves that no positive $\lambda_1, \lambda_2 > 0$ satisfy `alleeLowerBound a k₁ k₂ < lam₁ / lam₂ ∧ lam₁ / lam₂ < alleeUpperBoundPaper a k₁ k₂` on the intended parameter domain $a \in (0, 1)$, $0 < k_2 < a k_1$. In particular, even at concrete valid parameters such as $a = 1/3$, $D = 1$, $\lambda_1 = \lambda_2 = 1$, $k_1 = 1$, $k_2 = 1/6$ (which satisfy $\max\{\lambda_1, \lambda_2\} < 3 D / (a^2 - a + 1)$ and $0 < k_2 < a k_1$), the printed upper bound fails.
* **Amended upper bound and theorem (`Papers/arxiv_2412_17461/GeneralAllee.lean`)**:
  * `Papers.arxiv_2412_17461.alleeUpperBound` defines the corrected bound
    $$U(a, k_1, k_2) = \frac{2(a k_1 - k_2)(k_1 - k_2)\left((1 - a(1 - a))^{3/2} - (a + 1)\left(a - \frac{1}{2}\right)(a - 2)\right)}{(1 - a)^2 k_2^2}.$$
  * `Papers.arxiv_2412_17461.generalAllee_unique_stationary_repaired` proves that `(0, 0)` is the unique stationary solution of `Papers.arxiv_2412_17461.generalAlleeField a D lam₁ lam₂ k₁ k₂` under the amended inequality `L(a, k₁, k₂) < λ₁ / λ₂ < U(a, k₁, k₂)`.
  * `Papers.arxiv_2412_17461.alleeLowerBound_one_half` and `Papers.arxiv_2412_17461.alleeUpperBound_one_half` show that at $a = 1/2$ the amended bounds recover Eq. (2) of Theorem 1 verbatim.
  * `Papers.arxiv_2412_17461.exists_generalAllee_witness_one_third` ($a = 1/3$, $k_1 = 1$, $k_2 = 1/6$, $D = \lambda_1 = \lambda_2 = 1$) and `Papers.arxiv_2412_17461.exists_generalAllee_witness_two_thirds` ($a = 2/3$, $k_1 = 1$, $k_2 = 1/3$, $D = \lambda_1 = \lambda_2 = 1$) verify non-vacuity of the amended hypotheses on both sides of $a = 1/2$.

### 2. Lemma 7 Proof Step: Sign of $x_2$

* **Source location**: Proof of Lemma 7 in Section 3 of `arXiv:2412.17461v1` (`paper.tex`, line 399).
* **Printed formula**: The crossing coordinate $x_2$ of the nullcline $\mathcal{N}_y$ with $y = 1/(2\gamma)$ is written as
  $$x_2 = \frac{1}{2} + \frac{1}{2}\beta\left(1 - \frac{1}{2\gamma}\right)\left(\frac{1}{2\gamma} - \frac{1}{2}\right).$$
* **Note**: On $\mathcal{N}_y$ (Eq. (5)), $x = \gamma(y - \beta f(y))$, which at $y = 1/(2\gamma)$ evaluates to
  $$\nu_y\!\left(\frac{1}{2\gamma}\right) = \frac{1}{2} - \frac{1}{2}\beta\left(1 - \frac{1}{2\gamma}\right)\left(\frac{1}{2\gamma} - \frac{1}{2}\right) = \frac{1}{2} + \frac{\beta(1 - 2\gamma)(1 - \gamma)}{8\gamma^2}.$$
  Since $0 < \gamma < 1/2$ implies $1/(2\gamma) > 1$, the factor $(1 - 1/(2\gamma))(1/(2\gamma) - 1/2)$ is negative, so the printed `+` formula evaluates strictly below $1/2$ (hence below $x_1 = 1/2 + \alpha \sqrt{3}/36$, opposite to $x_2 > x_1$).
* **Formalized verification and repair (`Papers/arxiv_2412_17461/GlobalExtinction.lean`)**:
  * `Papers.arxiv_2412_17461.lemma_omega2_x2_sign_note` proves for all $\beta > 0$ and $\gamma \in (0, 1/2)$ satisfying Eq. (11) that the displayed `+` expression is strictly less than $1/2$, while `Papers.arxiv_2412_17461.nuY β γ (1 / (2 * γ))` equals $1/2 + \beta(1 - 2\gamma)(1 - \gamma)/(8\gamma^2)$ and strictly exceeds $1/2 + \alpha\sqrt{3}/36$.
  * `Papers.arxiv_2412_17461.no_stationary_mem_omega2` proves Lemma 7 directly from strict monotonicity of $y(y - 1)(y - 1/2)$ on $(1, \infty)$ (generalizing $\alpha, \beta \in (0, 4)$ to all $\alpha, \beta > 0$).

## Source & Attribution

* **Title**: *Heterogeneous carrying capacities and global extinction in metapopulations*
* **Authors / Creators**: Jakub Hesoun and Petr Stehlík
* **Copyright**: Copyright © 2024 Jakub Hesoun and Petr Stehlík (retained under CC BY 4.0)
* **Source**: [`arXiv:2412.17461v1`](https://arxiv.org/abs/2412.17461) (`https://arxiv.org/abs/2412.17461`, dated 2024-12-23; no DOI supplied)
* **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — [license deed](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`) and [legal code](https://creativecommons.org/licenses/by/4.0/legalcode) (`https://creativecommons.org/licenses/by/4.0/legalcode`)
* **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Adaptation / Modification Notice**: All Lean 4 source files (`Papers/arxiv-2412.17461.lean`, `Papers/arxiv-2412.17461/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from `arXiv:2412.17461v1`.
* **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or licensors is implied.

## Scope

* **Theorem 9 (Eq. (14))**: The printed upper bound $U(a, k_1, k_2)$ in `arXiv:2412.17461v1` has a reversed numerator sign and omits the square on $(1 - a)$ in its denominator, rendering the printed parameter interval empty for all $a \in (0, 1)$ and $0 < k_2 < a k_1$ (`Papers.arxiv_2412_17461.not_exists_params_ineq_paper`). This formalization establishes both the disproof of the printed bound and the amended theorem `Papers.arxiv_2412_17461.generalAllee_unique_stationary_repaired` using the corrected bound `Papers.arxiv_2412_17461.alleeUpperBound`, together with its $a = 1/2$ specialization and active witnesses at $a = 1/3$ and $a = 2/3$. See `## Formalization Notes`.
* **Sawtooth caricature (Eq. (15), Theorem 10)**: Equation (15) in `arXiv:2412.17461v1` specifies $f_{\mathrm{CAR}}(s)$ on $s < 1/4$, $s \in (1/4, 3/4)$, and $s > 3/4$; since the left and right limits agree at $1/4$ and $3/4$, `Papers.arxiv_2412_17461.sawtoothCaricature` formalizes its unique continuous extension to $\mathbb{R}$.
* **Global asymptotic stability proof (Theorem 1)**: Global convergence to $(0, 0)$ is proved via an explicit coercive gradient Lyapunov potential (`Papers.arxiv_2412_17461.metapopPotential`) and LaSalle's invariance principle, establishing global asymptotic stability in both $\mathbb{R}^2$ and the nonnegative quadrant $\{p \mid 0 \le p_1 \land 0 \le p_2\}$, as well as positive invariance of $[0, k]^2$ for $k \ge k_1 \ge k_2 > 0$.
* **Minor proof-text typographical slips in `arXiv:2412.17461v1`**:
  * In the proof of Lemma 3 (line 259 of `paper.tex`), $\gamma < 1/2$ is a typographical slip for $\gamma \in (1/2, 1)$.
  * In the proof of Lemma 6 (line 378 of `paper.tex`), the second evaluation label writes $\Psi^{-1}(\gamma/2)$ instead of $\Psi^{-1}(\gamma)$.
  * In the proof of Lemma 7 (line 399 of `paper.tex`), the displayed formula for $x_2$ writes $+$ instead of $-$ (documented in `## Formalization Notes` and `Papers.arxiv_2412_17461.lemma_omega2_x2_sign_note`).
  None of these proof slips invalidate Lemmas 3, 6, or 7, all of which are proved faithfully.

## Section and Theorem Mapping

| Source item (`arXiv:2412.17461v1`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Eq. (1), Section 1 | `Model.lean` | `Papers.arxiv_2412_17461.twoPatchField`, `Papers.arxiv_2412_17461.hasFDerivAt_twoPatchField`, `Papers.arxiv_2412_17461.locallyLipschitzOn_twoPatchField`, `Papers.arxiv_2412_17461.twoPatchField_stationary_mem_box` |
| Theorem 1, Eq. (2), Sections 1 & 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.isPositivelyInvariant_twoPatchField_nonnegBox`, `Papers.arxiv_2412_17461.existsUnique_globalForwardODESol_twoPatchField`, `Papers.arxiv_2412_17461.isLocallyAsymptoticallyStable_twoPatchField_zero`, `Papers.arxiv_2412_17461.metapopPotential`, `Papers.arxiv_2412_17461.global_extinction_main`, `Papers.arxiv_2412_17461.exists_global_extinction_witness` |
| Theorem 2, Section 2 | `SmallDiffusion.lean` | `Papers.arxiv_2412_17461.exists_small_diffusion_nine_stationary`, `Papers.arxiv_2412_17461.exists_small_diffusion_nine_nonneg_stationary` |
| Eqs. (3)–(5), Section 2 | `Model.lean` | `Papers.arxiv_2412_17461.balancedCubic`, `Papers.arxiv_2412_17461.balancedTwoPatchField`, `Papers.arxiv_2412_17461.twoPatchField_eq_zero_iff_balancedTwoPatchField`, `Papers.arxiv_2412_17461.isGlobalForwardODESol_twoPatchField_iff_balanced`, `Papers.arxiv_2412_17461.nuX`, `Papers.arxiv_2412_17461.nuY`, `Papers.arxiv_2412_17461.balancedTwoPatchField_eq_zero_iff_nullclines` |
| Lemma 3, Section 2 | `Model.lean` | `Papers.arxiv_2412_17461.exists_two_nonneg_stationary_balanced_of_gamma_eq_one_half`, `Papers.arxiv_2412_17461.exists_stationary_balanced_Ioo_of_gamma_mem_Ioo`, `Papers.arxiv_2412_17461.exists_three_nonneg_stationary_balanced_of_gamma_mem_Ioo` |
| Lemma 4, Eq. (6), Section 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.omegaHat1`, `Papers.arxiv_2412_17461.omegaHat2`, `Papers.arxiv_2412_17461.omegaHat3`, `Papers.arxiv_2412_17461.stationary_mem_omegaHat_of_ne_zero` |
| Lemma 5, Eq. (8), Section 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.omega1`, `Papers.arxiv_2412_17461.omega2`, `Papers.arxiv_2412_17461.stationary_mem_omega_of_ne_zero` |
| Lemma 6, Eq. (9), Section 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.no_stationary_mem_omega1` |
| Lemma 7, Eq. (11), Section 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.no_stationary_mem_omega2`, `Papers.arxiv_2412_17461.lemma_omega2_x2_sign_note` |
| Corollary 8, Eq. (12), Section 3 | `GlobalExtinction.lean` | `Papers.arxiv_2412_17461.eq_zero_of_balancedTwoPatchField_eq_zero` |
| Eq. (13), Theorem 9, Eq. (14), Section 4 | `Model.lean`, `GeneralAllee.lean` | `Papers.arxiv_2412_17461.alleeReaction`, `Papers.arxiv_2412_17461.generalAlleeField`, `Papers.arxiv_2412_17461.balancedAlleeField`, `Papers.arxiv_2412_17461.alleeLowerBound`, `Papers.arxiv_2412_17461.alleeUpperBoundPaper`, `Papers.arxiv_2412_17461.alleeUpperBound`, `Papers.arxiv_2412_17461.not_exists_params_ineq_paper`, `Papers.arxiv_2412_17461.generalAllee_unique_stationary_repaired`, `Papers.arxiv_2412_17461.alleeLowerBound_one_half`, `Papers.arxiv_2412_17461.alleeUpperBound_one_half`, `Papers.arxiv_2412_17461.exists_generalAllee_witness_one_third`, `Papers.arxiv_2412_17461.exists_generalAllee_witness_two_thirds` |
| Eq. (15), Theorem 10, Section 4 | `Model.lean`, `Sawtooth.lean` | `Papers.arxiv_2412_17461.sawtoothCaricature`, `Papers.arxiv_2412_17461.sawtoothTwoPatchField`, `Papers.arxiv_2412_17461.sawtooth_unique_stationary_iff`, `Papers.arxiv_2412_17461.sawtooth_witness_ge_branch`, `Papers.arxiv_2412_17461.sawtooth_witness_lt_branch`, `Papers.arxiv_2412_17461.sawtooth_witness_nonunique` |
| Section 5 | — | Literature and ecological discussion prose only (no formal statements) |

The umbrella module [`Papers/arxiv-2412.17461.lean`](Papers/arxiv_2412_17461/) re-exports all five modules above.

## Building

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2412_17461'
```
