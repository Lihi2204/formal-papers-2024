# Formalization of `arXiv:2410.03218v1`: Exact Recovery of Linear Systems with the $l_1$-Norm Estimator under Adversarial Noncentral Disturbances

* **Lean Namespace:** `Papers.arxiv_2410_03218`
* **Formalized Version:** `arXiv:2410.03218v1` (`ACC.tex`)

## Formalization Notes

The notes below record statement discrepancies and proof adjustments identified while formalizing
`ACC.tex` (*"Prevailing against Adversarial Noncentral Disturbances:
Exact Recovery of Linear Systems with the $l_1$-norm Estimator"*, Jihun Kim and Javad Lavaei,
`arXiv:2410.03218v1`) in Lean 4 under `namespace Papers.arxiv_2410_03218`.

All qualitative finite-time exact recovery results of the paper (`Definition 4`, `Theorem 1`,
`Theorem 2`, and `Theorem 3`) hold under the exact definitions and assumptions of `ACC.tex` and are
proved under standard Lean axioms. For the quantitative non-asymptotic bounds in Lemma 3, Lemma 4,
Theorem 2, and Theorem 3, the package provides both formal two-dimensional (`d = 2`) counterexamples
to the `p`-independent / `log(1 / p)`-free expressions as `p → 0^+` (`ErrataModel.lean`,
`ErrataCounterexample.lean`) and proved quantitative counterparts with explicit `p`-dependence and
linear scaling in `d` and `log(1 / δ)` (`FixedDirectionTail.lean`, `SignedSumBound.lean`,
`CoveringRecovery.lean`, `ArbitraryDisturbances.lean`).

---

### 1. Attack-Probability Dependence in Lemma 3 (`as245`, `eq. (19)`, `ACC.tex:481`)

#### Source statement vs. definitions (`ACC.tex:281–284, 306–312, 481`)

In Section II of `ACC.tex`:
* **Assumption 2** (`maxnorm`, `ACC.tex:281–284`) bounds the conditional vector sub-Gaussian norm
  $\|w_t\|_{\psi_2} \le \sigma_w$ given $\mathcal{F}_t$ unconditionally (including the idle mass
  $\mathbb{P}(w_t = 0 \mid \mathcal{F}_t) = 1 - p$ from Assumption 3).
* **Assumption 4** (`nondg`, `ACC.tex:306–312`) bounds the conditional second moment
  $\mathbb{E}[(x + w_t)(x + w_t)^\top \mid \mathcal{F}_t, w_t \neq 0] \succeq \lambda^2 I_d$
  conditioned on the attack event $\{w_t \neq 0\}$.

Lemma 3 (`as245`, `eq. (19)`, `ACC.tex:481`) states that under Assumptions 2, 3, and 4, for any unit
vector $y \in \mathbb{S}^{d-1}$, coordinate $i \in \{1, \dots, d\}$, and $T \ge 1$,
$$\sum_{t < T,\; w_t^i = 0} |y^\top x_t| \ge \frac{c \lambda^5 N_T}{\sigma_w^4}$$
with probability at least $1 - \exp(-\Theta(\lambda^4 N_T / \sigma_w^4))$, with $p$-independent
constants. In the proof (`ACC.tex:506–515`), the Cauchy–Schwarz / Paley–Zygmund truncation step
combines $\mathbb{E}[(y^\top(A^* x_{t-1} + w_{t-1}))^2 \mid \mathcal{F}_{t-1}, w_{t-1} \neq 0] \ge
\lambda^2$ with the unconditional fourth moment $\mathbb{E}[|y^\top w_{t-1}|^4 \mid \mathcal{F}_{t-1}]
\le C \sigma_w^4$ without dividing by $\mathbb{P}(w_{t-1} \neq 0 \mid \mathcal{F}_{t-1}) = p$.

#### Formal counterexample (`ErrataModel.lean`, `ErrataCounterexample.lean`)

When $p \in (0, 1 / 200]$ is small, an i.i.d. disturbance distribution in dimension $d = 2$ with
$A^* = 0$ and $x_0 = 0$ (`errataCounterexampleAttack2d p`) can place mass $(p - q) / 2$ on each of
$\pm(1, 1)$, mass $q / 4$ with $q = 2 p / \log(1 / (2 p))$ on each of the four heavy corners
$(\pm M, \pm M)$ of amplitude $M = \sqrt{\log(1 / (2 p))}$, and mass $1 - p$ on $(0, 0)$:
* `errataCounterexample2d_assumptions` proves that this family satisfies `IsStableMatrix`,
  `HasBoundedCondPsi2` ($\sigma_w = 2$), `HasProbabilisticAttack` ($p$), `IsNonDegenerateAttack`
  ($\lambda = \sqrt{2}$), and `IsSignRestrictedAttack` uniformly across all $p \in (0, 1 / 200]$.
* Along $y_\perp = (1, -1) / \sqrt{2}$ (`perpUnitVec2d`), diagonal attacks $\pm(1, 1)$ project to
  $0$, so $\mathbb{E}[|y_\perp^\top x_t|] = O(p / \sqrt{\log(1 / (2 p))})$ while $N_T \asymp p T$.
* `errataCounterexample2d_zero_attack_sum_small` and
  `not_unconditional_zero_attack_linear_lower_bound` prove that no universal constants $c, c_1 > 0$
  satisfy `eq. (19)` across $p \in (0, 1)$.

#### Formalized resolution (`FixedDirectionTail.lean`)

Retaining the exact definitions of Assumptions 2–4 from `ACC.tex`, `cond_trunc_abs_inner_ge` and
`lower_sum_zero_attack_bound` include the explicit factors of $p$ arising from conditioning on
$\{w_{t-1} \neq 0\}$, establishing
$$\sum_{t < T,\; w_t^i = 0} |y^\top x_t| \ge \frac{p^4 (1 - p) \lambda^4 T}{1120000 \sigma_w^3}$$
outside an event of probability at most
$\exp(-p^{14} (1 - p)^2 \lambda^{12} T / (16 \cdot 9800000000^2 \sigma_w^{12}))$.

---

### 2. `O(1 / p)` Horizon Thresholds in Lemma 4, Theorem 2, and Theorem 3 (`ACC.tex:534, 627, 743`)

#### Source statements (`eqs. (20), (28), (33)`)

* **Lemma 4** (`fixedy`, `eq. (20)`, `ACC.tex:534`) states a fixed-direction horizon threshold of
  the form $T \ge C \max\{1, \tau^{10}\} / (p(1-p)^2(1-\|A^*\|_2)^2) \log(1 / \delta)$ (where
  $\tau = \sigma_w / \lambda$).
* **Theorem 2** (`time`, `eq. (28)`, `ACC.tex:627`) and **Theorem 3** (`pless5`, `eq. (33)`,
  `ACC.tex:743`) state exact-recovery thresholds scaling as $1 / p$ without any $\log(1 / p)$
  factor as $p \to 0^+$.

#### Formal counterexamples (`ErrataCounterexample.lean`)

In the two-dimensional heavy-corner system `errataCounterexampleAttack2d p` ($\sigma_w = 2$,
$\lambda = \sqrt{2}$, $\tau = \sqrt{2}$, $A^* = 0$, $x_0 = 0$), at any horizon $T = \lfloor C_0 / p
\rfloor + 1$ with $C_0 > 0$:
* As $p \to 0^+$, the union bound over corner attacks satisfies $T q \le 2(C_0 + 1) / \log(1 / (2 p))
  \le 1 / 4$. On the complement event (probability at least $3 / 4$), every disturbance on
  $[0, T - 1]$ lies in $\mathrm{span}\{(1, 1)\}$, so $y_\perp^\top x_t = 0$ for all $0 \le t \le T$,
  $\sum_{t < T} z_t^1(y_\perp) = 0$, and every rank-one perturbation $\alpha \begin{bmatrix} 1 & -1 \\
  1 & -1 \end{bmatrix}$ (`α • perpRankOneMatrix2d`) achieves the exact same $l_1$-estimator
  objective as $A^* = 0$ (`errataCounterexample2d_nonunique_at_inv_p`).
* Consequently, unique recovery holds with probability at most $1 / 4 < 1 - \delta$ at $\delta =
  1 / 2$, formally refuting the $\log(1 / p)$-free $O(1 / p)$ bounds in Lemma 4
  (`not_inv_p_directional_margin_bound`), Theorem 2 (`not_inv_p_signRestricted_exactRecovery`), and
  Theorem 3 (`not_inv_p_arbitrary_exactRecovery`).

#### Formalized resolution (`SignedSumBound.lean`, `CoveringRecovery.lean`, `ArbitraryDisturbances.lean`)

* `fixed_y_zVar_sum_pos` (`SignedSumBound.lean`) proves fixed-direction positivity for
  $$T \ge \frac{2^{75} \max\{1, \tau^{12}\}}{p^{14}(1-p)^2(1-\|A^*\|_2)^2} \log\frac{3}{\delta}.$$
* `exactRecovery_signRestricted` (`CoveringRecovery.lean`) proves exact recovery with probability at
  least $1 - \delta$ for
  $$T \ge \frac{2^{85} d \max\{1, \tau^{12}\}}{p^{14}(1-p)^2(1-\|A^*\|_2)^2}
    \max\left\{1,\, \log\frac{d \max\{1, \tau\}}{\delta p (1-p) (1-\|A^*\|_2)}\right\},$$
  and `exactRecovery_arbitrary` (`ArbitraryDisturbances.lean`) proves the corresponding bound under
  $0 < p < 1 / 2$ without Assumption 5 (with $1 - 2 p$ in place of $1 - p$), preserving linear
  scaling in dimension $d$ and in $\log(1 / \delta)$ and implying both qualitative headline
  theorems (`achievesFiniteTimeExactRecovery_signRestricted` and
  `achievesFiniteTimeExactRecovery_arbitrary`).

---

### 3. Adapted Martingale Analysis for Signed Disturbance Sums (`ACC.tex:548–570`)

In the proof of Lemma 4 (`ACC.tex:548–570`), `ACC.tex` defines the full-horizon sign $\sigma$-algebra
$\mathcal{F}^i = \sigma\{\mathrm{sgn}(w_t^i) : 0 \le t \le T - 1,\; w_t^i \neq 0\}$ and treats
$(w_s)_{s < t}$ as conditionally sub-Gaussian given $\mathcal{F}^i$ while treating
$(\mathrm{sgn}(w_t^i))_{t < T}$ as deterministic constants. For general $\mathcal{F}_t$-adapted
adversarial policies (`Assumption 5`), future attack signs $\mathrm{sgn}(w_t^i)$ ($t > s$) may
depend arbitrarily on past disturbance realizations $w_s$ through $\mathcal{F}_t$, so conditioning
on $\mathcal{F}^i$ does not preserve the step-$s$ sub-Gaussian law.

In `SignedSumBound.lean`, `self_normalized_signed_sum_mgf` and `signed_sum_lower_tail` avoid
conditioning on future signs: because $x_t$ is $\mathcal{F}_t$-measurable and $\mathrm{sgn}(w_t^i)$
is conditionally symmetric around $0$ given $\mathcal{F}_t$, Hoeffding's lemma yields the adapted
supermartingale identity
$$\mathbb{E}\left[\exp\left(\sum_{t=0}^{T-1} \left(\theta \langle y, x_t \rangle \mathrm{sgn}(w_t^i)
  - \theta^2 \langle y, x_t \rangle^2\right)\right)\right] \le 1,$$
which is combined with the additive trajectory-energy tail bound `energy_sum_tail_bound`
($\sum_{t=0}^{T-1} \langle y, x_t \rangle^2 \le 8 \sigma_w^2 (T + 1 + u) / (1 - \|A^*\|_2)^2$ with
probability at least $1 - e^{-u}$, proved by conditional Jensen and adapted MGF induction).

---

### 4. Euclidean Norm Sub-Gaussian Factor and Parameter Guards in Theorem 2 (`ACC.tex:652, 669–673`)

Two localized inequalities in the proof of Theorem 2 require minor adjustments:
1. **`ACC.tex:652`**: For a $d$-dimensional sub-Gaussian vector $w_t$, the scalar Orlicz norm of its
   Euclidean norm $\|w_t\|_2$ carries a $\sqrt{d}$ factor ($\|\|w_t\|_2\|_{\psi_2} \le C \sqrt{d}
   \|w_t\|_{\psi_2}$) rather than $\|\|w_t\|_2\|_{\psi_2} \le \|w_t\|_{\psi_2}$. In
   `CoveringRecovery.lean`, `norm_sum_tail_bound` tracks this $\sqrt{d}$ factor explicitly via
   coordinate reduction; inside the covering-radius logarithm it contributes only to the existing
   $\log d$ term.
2. **`ACC.tex:669–673`**: To upper-bound $\lambda / \sigma_w$, `ACC.tex` chains $\lambda^2 d \le
   \mathbb{E}[\|w_t\|_2^2 \mid \mathcal{F}_t] \le C d \|w_t\|_{\psi_2} \le C d \sigma_w^2$,
   omitting the factor $p = \mathbb{P}(w_t \neq 0 \mid \mathcal{F}_t)$ on the left and comparing a
   second moment with an un-squared $\psi_2$-norm in the middle step. In `CoveringRecovery.lean` and
   `ArbitraryDisturbances.lean`, explicit $\max\{1, \cdot\}$ guards on $\tau = \sigma_w / \lambda$
   are retained directly, avoiding any unstated upper bound on $\lambda / \sigma_w$.

## Source & Attribution

* **Title:** *Prevailing against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the $l_1$-norm Estimator*
* **Authors:** Jihun Kim, Javad Lavaei
* **Copyright Notice:** Copyright © 2025 Jihun Kim and Javad Lavaei
* **Source URL:** [`https://arxiv.org/abs/2410.03218`](https://arxiv.org/abs/2410.03218) (`arXiv:2410.03218v1`, `math.OC`)
* **Published Venue & DOI:** *2025 American Control Conference (ACC)*, DOI [`10.23919/ACC63710.2025.11107807`](https://doi.org/10.23919/ACC63710.2025.11107807)
* **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [Canonical License Deed](https://creativecommons.org/licenses/by/4.0/) | [Full Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties:** In accordance with Section 5 of the Creative Commons Attribution 4.0 International Public License, the source work and this adapted formalization are provided "as-is" without representations or warranties of any kind.
* **Modifications / Adaptation & Non-Endorsement Notice:** The Lean 4 formalization in `Papers/arxiv_2410_03218/` and `Papers/arxiv_2410_03218.lean`, together with this documentation, is an AI-generated formalization adapted from `arXiv:2410.03218v1`. Neither the original authors nor the copyright holders endorse this adaptation.

## Scope and Verification

All theoretical definitions, lemmas, propositions, theorems, and remarks in Sections II–V of `ACC.tex` (`arXiv:2410.03218v1`) are formalized in Lean 4 and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

* **Sub-Gaussian preliminaries (Section III):** Orlicz $\psi_2$-norm for scalar and vector random variables (`Definitions 1–2`), tail and absolute-moment bounds, and sub-Gaussian norm bounds for signed disturbance sums.
* **System model and deterministic recovery (Sections II & IV):** Discrete-time LTI system $x_{t+1} = A^* x_t + w_t$, canonical filtration $\mathcal{F}_t = \sigma\{x_0, w_0, \dots, w_{t-1}\}$, Assumptions 1–5 (`stability`, `maxnorm`, `null`, `nondg`, `advnon`), the $l_1$-norm estimator $\arg\min_A \sum_{t=0}^{T-1} \|x_{t+1} - A x_t\|_1$, finite-time exact recovery (`Definition 4`), the deterministic directional optimality criterion (`Theorem 1`), and boundary remarks on unidirectional deception and zero-excitation non-uniqueness.
* **Exact recovery under sign-restricted attacks (Section V-A–B):** General Azuma–Hoeffding inequality (`Lemma 1`), conditional excitation lower bound (`Lemma 2`), zero-attack directional excitation bound (`Lemma 3`), adapted self-normalized martingale and trajectory-energy bounds for fixed-direction directional margin positivity (`Lemma 4`), Euclidean sphere covering bound (`Lemma 5`), and finite-time exact recovery (`Theorem 2`, `exactRecovery_signRestricted` and `achievesFiniteTimeExactRecovery_signRestricted`). Because Assumption 2 bounds $\|w_t\|_{\psi_2} \le \sigma_w$ given $\mathcal{F}_t$ unconditionally while Assumption 4 conditions on $\{w_t \neq 0\}$, explicit factors of $p$ enter the non-asymptotic bounds: `exactRecovery_signRestricted` establishes exact recovery with probability at least $1 - \delta$ for
  $$T \ge \frac{2^{85} d \max\{1, \tau^{12}\}}{p^{14}(1-p)^2(1-\|A^*\|_2)^2} \max\left\{1,\, \log\frac{d \max\{1, \tau\}}{\delta p (1-p) (1-\|A^*\|_2)}\right\}$$
  (with $\tau = \sigma_w / \lambda$), preserving linear scaling in $d$ and $\log(1 / \delta)$ and implying `AchievesFiniteTimeExactRecovery` (`Theorem 2`).
* **Exact recovery under arbitrary noncentral attacks (Section V-C):** Construction of the symmetrizing $\epsilon$-coupling $w_t^{(\epsilon)}$, verification of Assumptions 2–5 with parameters $(2p, 2\sigma_w, \lambda/\sqrt{2})$, passage to the vanishing-perturbation limit $\epsilon_k \to 0^+$, and finite-time exact recovery whenever $0 < p < 1/2$ without sign-symmetry assumptions (`Theorem 3`, `exactRecovery_arbitrary` and `achievesFiniteTimeExactRecovery_arbitrary`, with linear $d \log(\cdot)$ scaling and $1 - 2p$ in place of $1 - p$).
* **Formalized statement discrepancies and rate counterexamples (`## Formalization Notes`):** Two-dimensional ($d = 2$) heavy-corner disturbance families (`ErrataModel.lean`, `ErrataCounterexample.lean`) satisfying Assumptions 1–5 with uniform constants $(\sigma_w = 2, \lambda = \sqrt{2})$ across $p \in (0, 1 / 200]$ formally show that the $p$-independent zero-attack excitation bound in Lemma 3 (`eq. (19)`) and the $\log(1 / p)$-free $O(1 / p)$ thresholds in Lemma 4 (`eq. (20)`), Theorem 2 (`eq. (28)`), and Theorem 3 (`eq. (33)`) do not hold uniformly as $p \to 0^+$; see `## Formalization Notes` for details alongside the adapted martingale proof notes for Lemma 4 and Theorem 2.
* **Joint non-vacuity witnesses:** Concrete two-dimensional ($d = 2$, $A^* = \mathrm{diag}(1/2, 1/3)$) trajectories (`NonVacuity.lean`) showing that the joint hypotheses of Theorems 2 and 3 are simultaneously satisfied on non-trivial stochastic systems.

Section VI of `ACC.tex` presents empirical numerical experiments and is outside the scope of the mathematical formalization.

## Section-to-Module Mapping

| Paper Section (`ACC.tex`, `arXiv:2410.03218v1`) | Lean Module | Key Declarations (`Papers.arxiv_2410_03218`) |
|:--- |:--- |:--- |
| Section II & IV (`sysd`, `l1est`, `fer`, `optim`, Remarks) | [`Model.lean`](Papers/arxiv_2410_03218/Model.lean) | `stateSeq`, `canonicalFiltration`, `IsStableMatrix`, `HasBoundedCondPsi2`, `HasProbabilisticAttack`, `IsNonDegenerateAttack`, `IsSignRestrictedAttack`, `l1EstimatorSolutions`, `AchievesFiniteTimeExactRecovery`, `zVar`, `exactRecovery_of_forall_sphere_pos`, `scalar_unidirectional_attack_deception`, `zero_trajectory_nonunique` |
| Section III (`subg`, `subgvec`, `moment`) | [`SubGaussian.lean`](Papers/arxiv_2410_03218/SubGaussian.lean) | `psi2Norm`, `IsSubgaussian`, `vecPsi2Norm`, `IsSubgaussianVec`, `integral_abs_pow_le`, `hoeffding_abs_ge`, `hoeffding_ge`, `hoeffding_le`, `vecPsi2Norm_toEuclideanLin_le` |
| Section III & V-A (`hoeffding`, `as245`) | [`Concentration.lean`](Papers/arxiv_2410_03218/Concentration.lean) | `adapted_mgf_prod_le`, `adapted_sum_ge_le`, `attack_set_card_tail`, `attack_then_idle_count_tail` |
| Section V-A (`as13`, `fixed`) | [`FixedDirectionTail.lean`](Papers/arxiv_2410_03218/FixedDirectionTail.lean) | `adapted_sum_ge_le_of_nonpos_mean`, `cond_trunc_abs_inner_ge`, `lower_sum_zero_attack_bound` |
| Section V-A–B (signed disturbance sums & `fixedy`) | [`SignedSumBound.lean`](Papers/arxiv_2410_03218/SignedSumBound.lean) | `energy_sum_tail_bound`, `self_normalized_signed_sum_mgf`, `signed_sum_lower_tail`, `fixed_y_zVar_sum_pos` |
| Section V-B (`covering`, `time`) | [`CoveringRecovery.lean`](Papers/arxiv_2410_03218/CoveringRecovery.lean) | `sphere_covering_number_le`, `exists_sphere_net`, `forall_sphere_zVar_sum_ge_of_signRestricted`, `exactRecovery_signRestricted`, `achievesFiniteTimeExactRecovery_signRestricted` |
| Section V-C (`vtvt` coupling construction) | [`SymmCoupling.lean`](Papers/arxiv_2410_03218/SymmCoupling.lean) | `uniformSeqMeasure`, `balancingThreshold`, `symmAttackVec`, `augFiltration`, `condExpKernel_integral_le_of_augFiltration` |
| Section V-C (`vtvt`, `ntfinal` parameter transfer) | [`SymmAssumptions.lean`](Papers/arxiv_2410_03218/SymmAssumptions.lean) | `symmAttackVec_hasProbabilisticAttack`, `symmAttackVec_isNonDegenerateAttack`, `symmAttackVec_hasBoundedCondPsi2`, `symmAttackVec_isSignRestrictedAttack`, `symmAttackVec_assumptions` |
| Section V-C (`pless5`, `timeeq3`, `finafafaf`) | [`ArbitraryDisturbances.lean`](Papers/arxiv_2410_03218/ArbitraryDisturbances.lean) | `forall_sphere_zVar_sum_ge_of_arbitrary`, `exactRecovery_arbitrary`, `achievesFiniteTimeExactRecovery_arbitrary` |
| Heavy-corner rate counterexample model (`d = 2`) | [`ErrataModel.lean`](Papers/arxiv_2410_03218/ErrataModel.lean) | `perpUnitVec2d`, `perpRankOneMatrix2d`, `errataCounterexampleStep2d`, `errataCounterexampleAttack2d`, `integral_comp_errataStep2d`, `errataCounterexample2d_assumptions` |
| Formal refutations of `eqs. (19), (20), (28), (33)` | [`ErrataCounterexample.lean`](Papers/arxiv_2410_03218/ErrataCounterexample.lean) | `errataCounterexample2d_zero_attack_sum_small`, `not_unconditional_zero_attack_linear_lower_bound`, `errataCounterexample2d_nonunique_at_inv_p`, `not_inv_p_directional_margin_bound`, `not_inv_p_signRestricted_exactRecovery`, `not_inv_p_arbitrary_exactRecovery` |
| Joint hypothesis non-vacuity (`d = 2`) | [`NonVacuity.lean`](Papers/arxiv_2410_03218/NonVacuity.lean) | `witnessMatrix2d`, `signRestricted_nonvacuity_witness_2d`, `arbitrary_nonvacuity_witness_2d` |
| Umbrella export | [`../arxiv_2410_03218.lean`](Papers/arxiv_2410_03218/) | Re-exports all modules above |
