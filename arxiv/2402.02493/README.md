# Indicator Random Processes and its Application for Modeling Open Stochastic Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

> Valery Doobko and Elena Karachanskaya, *"Indicator Random Processes and its Application for
> Modeling Open Stochastic Systems"*, `arXiv:2402.02493v1` (4 February 2024).

## Formalization Notes

**Paper**: Valery Doobko and Elena Karachanskaya, *"Indicator Random Processes and its Application
for Modeling Open Stochastic Systems"*, `arXiv:2402.02493v1` (4 February 2024),
https://arxiv.org/abs/2402.02493v1.

The notes below record five statement discrepancies encountered while formalizing `arXiv:2402.02493v1` in
Lean 4, together with their Lean counterexample witnesses (on probability and stochastic-process
models satisfying the paper's standing assumptions) and the corresponding amended theorems,
followed by routine formalization notes on tacit conventions.

---

### Note

#### 1. Subsection 4.3, Theorem 2 (Eq. (17), line 456; re-quoted on line 678)

- **Source statement (`arXiv:2402.02493v1`)**: Eq. (17) states the Cauchy problem for the
  Kac characteristic function $I(t)$ of Eq. (16) (line 449) with initial condition
  $I(0) = 0$ and $\frac{dI(0)}{dt} = i c \beta$.
- **Note**: At $t = 0$, the integral in the exponent of Eq. (16) vanishes
  identically, so $I(0) = E[\exp(0)] = 1 \neq 0$ on every probability space.
- **Counterexample witness**: `Papers.arxiv_2402_02493.erratum1_kacCharFun_zero_ne_zero` in
  `Papers/arxiv_2402_02493/KacTelegraph.lean` (instantiated on a homogeneous Poisson process of rate
  $\lambda = 1$ with $c = 1, \beta = 1$).
- **Formalized statement**: `Papers.arxiv_2402_02493.kacCharFun_cauchyProblem` (and its concrete
  realization `Papers.arxiv_2402_02493.exists_homogeneousPoissonProcess_kacCharFun_cauchyProblem`) in
  `Papers/arxiv_2402_02493/KacTelegraph.lean`, establishing $I''(t) + 2\lambda I'(t) + c^2\beta^2
  I(t) = 0$ with $I(0) = 1$ and $I'(0) = i c \beta$.

#### 2. Subsection 4.4, Theorem 3 (Eq. (21), line 535)

- **Source statement (`arXiv:2402.02493v1`)**: Eq. (21) prints the second-order
  differential equation for the joint characteristic function $J(t)$ as
  $$\frac{d^2 J(t)}{dt^2} + 0.5\bigl(4\lambda + [\alpha^2 + \beta^2]b^2\bigr)\frac{dJ(t)}{dt}
    + 0.5\bigl(\lambda\alpha^2 + 0.5\alpha^2\beta^2 b^2 + \lambda\beta^2\bigr)b^2\beta^2 J(t) = 0,$$
  with an extra factor of $\beta^2$ multiplying the zeroth-order coefficient.
- **Note**: As confirmed both by the final line of the proof in `main.tex` (line 664, after
  noting that $0.5\alpha^2\beta^2 b^2$ on line 664 is a display slip for $0.5(\alpha^2 + \beta^2)b^2$
  from line 640) and by the specialization display Eq. (28) (line 688), the zeroth-order
  coefficient has no extra $\beta^2$ factor: it is
  $0.5(\lambda\alpha^2 + 0.5\alpha^2\beta^2 b^2 + \lambda\beta^2)b^2 J(t)$.
- **Counterexample witness**: `Papers.arxiv_2402_02493.erratum2_subspaceSwitching_paper_ode_ne_zero`
  in `Papers/arxiv_2402_02493/SubspaceSwitchingODE.lean` (at $\lambda = 1, b = 1, \alpha = 1,
  \beta = 2, t = 1$ on a homogeneous Poisson probability space, where $J(1) > 0$ so multiplying the
  zeroth-order term by $\beta^2 = 4$ makes the left-hand side strictly nonzero).
- **Amended theorems**: `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ici`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ioi`, and
  `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_ode_Ici` in
  `Papers/arxiv_2402_02493/SubspaceSwitchingODE.lean`.

#### 3. Subsection 4.4, Closed-Form Delay-Center Characteristic Function (Eq. (29), lines 714–765 and line 719)

- **Source statement (`arXiv:2402.02493v1`)**: Solving Eq. (29)
  $$\frac{d^2 J_1(t)}{dt^2} + 0.5(\beta^2 b^2 + 4\lambda)\frac{dJ_1(t)}{dt}
    + 0.5\lambda\beta^2 b^2 J_1(t) = 0$$
  with initial values $J_1(0) = 1$ and $J_1'(0) = -0.5\beta^2 b^2$ (line 723), lines 714–715 and
  762–765 write the exponents as
  $\bigl(-0.5(\beta^2 b^2 + 4\lambda) \pm \sqrt{\frac{1}{4}\beta^4 b^4 + 4\lambda^2}\bigr)t$ and
  derive $C_2 = \bigl(\frac{1}{16}\lambda^{-2}\beta^4 b^4 + 1\bigr)^{-0.5}$, $C_1 = 1 - C_2$ (lines
  736–755). Line 719 also asserts $\frac{1}{4}(\beta^2 b^2 + 4\lambda)^2 > \frac{1}{4}\beta^4 b^4 +
  4\lambda^2$ and $\lim_{t \to \infty} J_1(t) = 0$.
- **Note**: For $\rho^2 + p\rho + q = 0$ with $p = \frac{1}{2}(\beta^2 b^2 + 4\lambda)$ and
  $q = \frac{1}{2}\lambda\beta^2 b^2$, the quadratic roots are
  $\rho_{\pm} = \frac{-p \pm \sqrt{p^2 - 4q}}{2} = \frac{1}{2}\bigl(-\frac{1}{2}(\beta^2 b^2 +
  4\lambda) \pm \sqrt{\frac{1}{4}\beta^4 b^4 + 4\lambda^2}\bigr)$; lines 714–715 omit the outer
  factor $\frac{1}{2}$, and lines 736–746 equate $J_1(t)$ (without differentiating in $t$ and with
  $+0.5\beta^2 b^2$ on the left-hand side) to determine $(C_1, C_2)$. The true coefficients are
  $C_{1,2} = \frac{1}{2}\bigl(1 \pm \frac{2\lambda - \frac{1}{2}\beta^2 b^2}{\sqrt{\frac{1}{4}\beta^4
  b^4 + 4\lambda^2}}\bigr)$. Moreover, the strict inequality on line 719 and the limit
  $\lim_{t \to \infty} J_1(t) = 0$ require $\beta \neq 0$ and $b \neq 0$ (in addition to
  $\lambda > 0$), since $J_1(t) = 1$ for all $t$ whenever $\beta b = 0$.
- **Counterexample witness**: `Papers.arxiv_2402_02493.erratum3_delayCenter_paper_solution_ne` and
  `Papers.arxiv_2402_02493.delayCenterRealCharFun_eq_one_of_mul_eq_zero` in
  `Papers/arxiv_2402_02493/DelayCenterCharFun.lean` (showing on a joint Poisson–Wiener delay-center
  model with $\lambda = 1, b = 1, \beta = 2, t = 2$ that the printed formula disagrees with $J_1(2)$
  and fails $J_1'(0) = -\frac{1}{2}\beta^2 b^2$).
- **Amended theorems**: `Papers.arxiv_2402_02493.delayCenterRealCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.delayCenterDriftlessCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_eq_closedForm`,
  `Papers.arxiv_2402_02493.delayCenterClosedForm_pos`,
  `Papers.arxiv_2402_02493.delayCenter_quarter_sq_gt_discriminant_sq_iff`, and
  `Papers.arxiv_2402_02493.tendsto_delayCenterRealCharFun_atTop_zero` in
  `Papers/arxiv_2402_02493/DelayCenterCharFun.lean`.

#### 4. Subsection 4.5, Unlabelled Lemma 2 (lines 781–829)

- **Source statement (`arXiv:2402.02493v1`)**: Lemma 2 asserts an unqualified one-to-one
  correspondence between the probabilities $\mathrm{Prob}(A_j)$ of independent events $A_1, \ldots,
  A_{n-1}$ and the probabilities $\mathrm{Prob}(B_r)$ ($r = 1, \ldots, n - 1$) of the incompatible
  events $B_1 = A_1$, $B_j = A_j \cap \bigcap_{k=1}^{j-1} \bar{A}_k$, $B_n = \bigcap_{k=1}^{n-1}
  \bar{A}_k$, via $\mathrm{Prob}(A_j) = \mathrm{Prob}(B_j) / \bigl(1 - \sum_{k=1}^{j-1}
  \mathrm{Prob}(B_k)\bigr)$ (line 825).
- **Note**: Because $1 - \sum_{k=1}^{j-1}\mathrm{Prob}(B_k) = \prod_{k=1}^{j-1}(1 -
  \mathrm{Prob}(A_k))$, whenever $\mathrm{Prob}(A_k) = 1$ for some $k \le n - 2$ the denominator
  vanishes for all $j > k$ and $\mathrm{Prob}(B_j) = 0$ regardless of $\mathrm{Prob}(A_{k+1}),
  \ldots, \mathrm{Prob}(A_{n-1})$, so injectivity fails on the boundary where $\mathrm{Prob}(A_k) =
  1$ for $k \le n - 2$.
- **Counterexample witness**: `Papers.arxiv_2402_02493.erratum4_lemma2_not_injective_at_prob_one` in
  `Papers/arxiv_2402_02493/VariableStructure.lean` ($n = 3$ on $[0, 1]^2$ with Lebesgue measure,
  proper non-empty independent events with $\mathrm{Prob}(A_1) = \mathrm{Prob}(A'_1) = 1$ and
  $\mathrm{Prob}(A_2) = 1/4 \neq 3/4 = \mathrm{Prob}(A'_2)$ producing identical
  $\mathrm{Prob}(B_1) = 1, \mathrm{Prob}(B_2) = 0, \mathrm{Prob}(B_3) = 0$).
- **Amended theorems**: `Papers.arxiv_2402_02493.indepToPartitionProbsEquiv` (bijection on
  $\{q \in [0, 1]^{n-1} \mid \forall k \in \{1, \ldots, n - 2\},\, q_k < 1\}$ onto
  $\{p \in \mathbb{R}_{\ge 0}^{n-1} \mid \sum_{r=1}^{n-1} p_r \le 1 \text{ and } \forall r \in
  \{1, \ldots, n - 2\},\, \sum_{k=1}^r p_k < 1\}$),
  `Papers.arxiv_2402_02493.openIndepToPartitionProbsEquiv` (bijection on $(0, 1)^{n-1}$ onto the open
  simplex, matching line 863), and unconditional surjectivity onto the full probability simplex
  `Papers.arxiv_2402_02493.exists_iIndepSet_incompatibleEvents_prob_eq` in
  `Papers/arxiv_2402_02493/VariableStructure.lean`.

#### 5. Subsection 4.5, Eq. (32) (lines 873–897)

- **Source statement (`arXiv:2402.02493v1`)**: To ensure well-posedness of the inhomogeneous Poisson
  cumulative parameter $a_j(t) = -\frac{1}{2}\ln\bigl(1 - 2 p_j(\chi(t))\bigr) = -\frac{1}{2}\ln
  \frac{1 - \sum_{k=1}^j p_k(t) - p_j(t)}{1 - \sum_{k=1}^{j-1} p_k(t)}$ (Eq. (31)), Eq. (32)
  (line 889) and line 894 write the non-strict inequality
  $1 - \sum_{k=1}^j p_k(t) - p_j(t) \ge 0$.
- **Note**: For any inhomogeneous Poisson odd-parity event, $\mathrm{Prob}(A_j) =
  \frac{1}{2}(1 - e^{-2 a_j(t)}) < \frac{1}{2}$ strictly for every real $a_j(t)$. At equality
  $1 - \sum_{k=1}^j p_k(t) - p_j(t) = 0$ (equivalently $p_j(t) = \sum_{k=j+1}^n p_k(t)$), one needs
  $p_j(\chi(t)) = 1/2$, so the logarithm argument vanishes and no finite Poisson intensity exists
  (for example at $n = 2$, $p = (1/2, 1/2)$, which satisfies $p_1 \le p_2$ and Eq. (32)).
  (Minor typographical slips on line 864, which prints $-2 p_j(\chi(t))$ instead of $1 - 2
  p_j(\chi(t))$, and a stray `]` in Eq. (31) are corrected in Eq. (31) itself.)
- **Counterexample witness**:
  `Papers.arxiv_2402_02493.erratum5_non_strict_denominator_no_poisson_intensity` in
  `Papers/arxiv_2402_02493/VariableStructure.lean`.
- **Amended theorems**: `Papers.arxiv_2402_02493.exists_poissonCumulativeIntensity_iff` and
  `Papers.arxiv_2402_02493.existsUnique_poissonCumulativeIntensity` (necessary and sufficient strict
  dominance $p_j < \sum_{k=j+1}^n p_k$), together with the monotone-ranking sufficiency lemma
  `Papers.arxiv_2402_02493.lt_sum_Ioi_of_monotone_of_lt_last` and full process-level realization
  `Papers.arxiv_2402_02493.exists_inhomogeneousPoissonProcess_family` in
  `Papers/arxiv_2402_02493/VariableStructure.lean`.

---

### Formalization Notes (Standing Conventions)

- **Positive Poisson rates in long-time limits (Subsection 4.2, lines 394 and 412–413)**: As is
  standard for stationary Poisson processes, the long-time limits $D(\infty) = \frac{3}{4} b^2$ and
  $\lim_{t \to \infty} \sum_{s=0}^\infty \mathrm{Prob}(N(t) = 2s) = \lim_{t \to \infty}
  \sum_{s=0}^\infty \mathrm{Prob}(N(t) = 2s + 1) = 0.5$ implicitly assume strictly positive rates
  $\mu_1 > 0, \mu_2 > 0$ and $\mu > 0$ (at rate $0$, $N(t) = 0$ almost surely for all $t$). These
  positivity conditions are stated explicitly in `tendsto_productPoissonDiffCoeff_atTop`,
  `IsHomogeneousPoissonProcess.tendsto_tsum_prob_even_atTop`, and
  `IsHomogeneousPoissonProcess.tendsto_tsum_prob_odd_atTop`.
- **Integer-valued Poisson counting process in Subsection 4.4 (lines 520 and 532)**: Theorem 3
  states that $N(t)/\pi$ is the stationary Poisson process of rate $\lambda$, so $\cos N(t) =
  \cos(\pi M(t))$ for the integer-valued counting process $M(t) = N(t)/\pi$. The formalization
  parametrizes the counting process directly by $M : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{N}$
  of rate $r$.

## Source & Attribution

- **Title**: Indicator Random Processes and its Application for Modeling Open Stochastic Systems
- **Authors**: Valery Doobko and Elena Karachanskaya
- **Copyright**: Copyright © 2024 Valery Doobko, Elena Karachanskaya (retained under the source
  license)
- **Source**: https://arxiv.org/abs/2402.02493v1 (`arXiv:2402.02493v1`, MSC 37H05, 60K37)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed as-is and provided without warranties
  of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2402_02493*` and
  the companion documentation files `README.md` constitute an AI-generated
  formalization adapted from `arXiv:2402.02493v1`, translating its definitions, theorems, and proofs
  into machine-checked Lean 4 (including explicit statement repairs documented in `## Formalization Notes`). No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

Every formalizable definition, property, lemma, theorem, and remark of `arXiv:2402.02493v1`
(Sections 2, 3, 4.1–4.5, and Conclusion) is formalized and proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem`
pillars, and zero unproved conjecture hypotheses. All stochastic models are formalized on measure-
theoretic probability spaces, Poisson point-process laws, and filtered Brownian Itô integrals, with
concrete inhabited Poisson and Poisson–Wiener realizations verifying joint consistency of every
hypothesis bundle.

Statement discrepancies identified in `arXiv:2402.02493v1` (along with compiling counterexample
witnesses and amended theorems) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2402.02493v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2402_02493`) |
|:--- |:--- |:--- |
| **§2** Indicator random process (Definition 1, Property 1, Property 2, Definition 2, Lemma 1) & **§3** Mixture characteristic function (Theorem 1) & Conditionally periodic parity (Definition 3, Eqs. (9)–(10)) | [`IndicatorProcess.lean`](Papers/arxiv_2402_02493/IndicatorProcess.lean) | `IsIndicatorProcess`, `IsIndicatorProcess.rpow_eq_self`, `IsIndicatorProcess.integral_eq_prob_eq_one`, `AreIncompatible`, `IsCompleteIncompatibleGroup`, `incompatibleGroup`, `isCompleteIncompatibleGroup_incompatibleGroup`, `mixtureProcess`, `charFun_mixtureProcess`, `charFun_mixtureProcess_succ`, `IsConditionallyPeriodicIndicator`, `evenParityIndicator`, `oddParityIndicator`, `IsHomogeneousPoissonProcess`, `exists_homogeneousPoissonProcess_model` |
| **§4.1** Regime-switching and subspace-switching Itô SDEs (Eq. (8)) & **§4.2** Random time delay centers and product-Poisson diffusion (Eqs. (11)–(14)) | [`SwitchingDiffusion.lean`](Papers/arxiv_2402_02493/SwitchingDiffusion.lean) | `IsRegimeSwitchingSDE`, `IsSubspaceSwitchingSDE`, `IsSubspaceSwitchingSDE.add_ae_eq_kac`, `IsDelayCenterSDE`, `IsOneDimDelayCenterWithDrift`, `IsOneDimDelayCenterDriftless`, `isOneDimDelayCenterWithDrift_iff_driftless`, `delayCenterDriftlessCharFun`, `evenParityIndicator_mul`, `three_quarters_lt_tsum_prob_even_mul_of_hasLaw_poissonMeasure`, `productPoissonDiffCoeff`, `tendsto_productPoissonDiffCoeff_atTop`, `exists_productPoisson_delayCenter_model` |
| **§4.3** Kac one-dimensional random-velocity model and telegraph PDE (Eq. (15), Eq. (16), Theorem 2, Eqs. (17)–(18), Remark 2) | [`KacTelegraph.lean`](Papers/arxiv_2402_02493/KacTelegraph.lean) | `kacForwardDisplacement`, `kacBackwardDisplacement`, `kacDisplacement`, `kacCharFun`, `kacCharFun_zero`, `erratum1_kacCharFun_zero_ne_zero`, `kacCharFun_cauchyProblem`, `kacInverseFourierDensity`, `kacInverseFourierDensity_telegraph_pde` |
| **§4.4** Two-dimensional subspace-switching diffusion and conditional-Gaussian reduction (Eq. (20), Eqs. (22)–(23)) | [`SubspaceSwitching.lean`](Papers/arxiv_2402_02493/SubspaceSwitching.lean) | `charFun_itoIntegral_eq_integral_exp_neg_half_itoQuadVar`, `subspaceSwitchingX`, `subspaceSwitchingY`, `subspaceSwitchingX_add_subspaceSwitchingY_indist`, `subspaceSwitchingCharFun`, `subspaceSwitchingFactor`, `subspaceSwitchingRealCharFun`, `subspaceSwitchingCharFun_eq_real` |
| **§4.4** Volterra integral system, $C^\infty$ regularity, and Theorem 3 ODE (Theorem 3, Eq. (21), Eqs. (24)–(25)) | [`SubspaceSwitchingODE.lean`](Papers/arxiv_2402_02493/SubspaceSwitchingODE.lean) | `subspaceSwitchingAuxK`, `subspaceSwitching_volterra_system`, `contDiffOn_subspaceSwitchingRealCharFun`, `subspaceSwitchingRealCharFun_ode_Ici`, `subspaceSwitchingRealCharFun_ode_Ioi`, `subspaceSwitchingCharFun_ode_Ici`, `erratum2_subspaceSwitching_paper_ode_ne_zero` |
| **§4.4** Delay-center specialization, closed-form characteristic functions, asymptotics, and joint realization (Eqs. (28)–(29), lines 671–777) | [`DelayCenterCharFun.lean`](Papers/arxiv_2402_02493/DelayCenterCharFun.lean) | `delayCenterDriftlessCharFun_eq_subspaceSwitchingCharFun`, `delayCenterRealCharFun_ode_Ici`, `delayCenterDiscriminant`, `delayCenterClosedForm`, `delayCenterRealCharFun_eq_closedForm`, `delayCenterDriftlessCharFun_eq_closedForm`, `tendsto_delayCenterRealCharFun_atTop_zero`, `subspaceSwitchingClosedForm`, `subspaceSwitchingRealCharFun_eq_closedForm`, `erratum3_delayCenter_paper_solution_ne`, `exists_subspaceSwitching_and_delayCenter_model` |
| **§4.5** Variable-structure partitions and inhomogeneous Poisson cumulative intensities (Subsection 4.5, Lemma 2, Eqs. (30)–(32)) & **Conclusion** | [`VariableStructure.lean`](Papers/arxiv_2402_02493/VariableStructure.lean) | `incompatibleEvents`, `forwardPartitionProbs`, `inverseIndepProbs`, `erratum4_lemma2_not_injective_at_prob_one`, `indepToPartitionProbsEquiv`, `openIndepToPartitionProbsEquiv`, `exists_iIndepSet_incompatibleEvents_of_completeGroup`, `IsInhomogeneousPoissonProcess`, `poissonCumulativeIntensity`, `erratum5_non_strict_denominator_no_poisson_intensity`, `existsUnique_poissonCumulativeIntensity`, `lt_sum_Ioi_of_monotone_of_lt_last`, `exists_inhomogeneousPoissonProcess_family`, `concrete_variable_structure_poisson_realization` |
| **Umbrella** | [`../arxiv_2402_02493.lean`](Papers/arxiv_2402_02493/) | Re-exports all seven modules |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2402_02493'
```
