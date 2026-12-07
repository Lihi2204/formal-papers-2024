# `arXiv:2410.02833` — *Asymmetry of the Relative Entropy in the Regularization of Empirical Risk Minimization*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor  
**Source**: `TIT2023_Arxiv_v2.tex` *(arXiv abstract/listing title: *On the Asymmetry of Relative Entropy Regularization in Empirical Risk Minimization*; manuscript `\title` as above)*  
**Umbrella Target**: `Papers.arxiv_2410_02833` ([`Papers/arxiv-2410.02833.lean`](Papers/arxiv_2410_02833/))  
**Formalization notes**: `## Formalization Notes` (8 machine-checked formalization notes + minor edge cases)  
**Axioms & Verification**: Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]` — **zero `sorry`, zero `megatheorem`s, zero open conjectures, zero warnings/linter errors**). Every `.lean` module sits strictly below the 1,500-line cap (`max = 1,363` LOC).

## Formalization Notes

Every repair hypothesis or deviation from the literal prose of
`TIT2023_Arxiv_v2.tex`
is documented below:
(1) exact source location, (2) mathematical explanation, (3) compiling Lean 4 counterexample
satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

*(Note on theorem/corollary numbering: `cgitIEEE.sty` defines `\newtheorem{corollary}[lemma]{Corollary}`, so `lemma` and `corollary` environments share a single counter in compiled PDF output. Below we always cite exact `.tex` labels and line ranges.)*

All 8 formalization notes identified in the paper are verified by machine-checked, `sorry`-free
Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean), [`ErrataAsymmetry.lean`](Papers/arxiv_2410_02833/ErrataAsymmetry.lean),
[`AppALeibniz.lean`](Papers/arxiv_2410_02833/AppALeibniz.lean), and [`Examples.lean`](Papers/arxiv_2410_02833/Examples.lean).

---

### Note 1: Support-Only Positivity of $\beta + L_{\mathbf{z}}$ Fails for Global Type-II Optimality
- **Location**: Section III, Theorem 3.1 (lines 373–401, specifically the support-only positivity condition at lines 380–382), Lemma 3.2 (lines 437–446), lines 474–479, and Appendix C (lines 1875–2060).
- **Mathematical issue**: Theorem 3.1 assumes only
  $\forall \boldsymbol{\theta} \in \mathrm{supp}(Q),\; 0 < \beta + L_{\mathbf{z}}(\boldsymbol{\theta})$.
  When $L_{\mathbf{z}}$ takes smaller values outside $\mathrm{supp}(Q)$, this allows $\beta < 0$
  with $\beta + L_{\mathbf{z}}(\boldsymbol{\theta}) < 0$ off $\mathrm{supp}(Q)$. A competing
  probability measure $\sigma \in \bigtriangledown_Q(\mathcal{M})$ (having $Q \ll \sigma$) may
  assign positive mass outside $\mathrm{supp}(Q)$ where $L_{\mathbf{z}}$ is small, achieving
  strictly smaller $\bigtriangledown_Q$-objective than the Type-II Gibbs density
  $\bar{P}^{(Q)}_{\mathbf{z},\lambda}$ and breaking
  $\inf_{P \in \bigtriangledown_Q} = \inf_{P \in \bigcirc_Q}$.
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean)):
  - `Papers.arxiv_2410_02833.erratum1_type2Minimizer_fails_without_global_nonneg`: on `Fin 3` with separable
    nonnegative risk $L = (20, 40, 0)$, reference $Q$ supported on $\{0, 1\}$, $\lambda = 21/11$,
    and $\beta = -19$, `∀ θ ∈ Q.support, 0 < beta + L θ` and `IsType2Param Q L lam beta` both hold,
    yet `¬ IsType2Minimizer Q L lam (type2Measure Q L lam beta)` and
    `sInf ((lintegralType2Obj Q L lam) '' triangleDownSet Q) < sInf ((lintegralType2Obj Q L lam) '' circleSet Q)`.
- **Sharp amended theorems** ([`Type2Variational.lean`](Papers/arxiv_2410_02833/Type2Variational.lean), [`Normalization.lean`](Papers/arxiv_2410_02833/Normalization.lean)):
  - Adding the sharp global nonnegativity condition `∀ θ, 0 ≤ beta + L θ` yields global optimality:
    `Papers.arxiv_2410_02833.lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet`,
    `Papers.arxiv_2410_02833.isType2Minimizer_type2Measure`,
    `Papers.arxiv_2410_02833.isType2Minimizer_iff_eq_type2Measure`,
    `Papers.arxiv_2410_02833.isLeast_lintegralType2Obj_triangleDownSet`,
    `Papers.arxiv_2410_02833.sInf_lintegralType2Obj_triangleDownSet_eq_circleSet`, and
    `Papers.arxiv_2410_02833.isType2Minimizer_type2Optimal` / `Papers.arxiv_2410_02833.isType2Minimizer_type2Optimal_of_le`.
  - Meanwhile, the ancillary optimization problem restricted to $\bigcirc_Q(\mathcal{M})$ requires
    only $Q$-a.e. nonnegativity (`Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Measure`).

---

### Note 2: Non-Uniqueness of the Type-II Minimizer When $D_{\mathrm{KL}}(Q \Vert \bar{P}) = \infty$
- **Location**: Section III, Theorem 3.1 (lines 373–401), ancillary Lemma 3.1 (lines 423–427), and Appendix B (lines 1673–1874).
- **Mathematical issue**: Even when $0 < \beta + L_{\mathbf{z}}(\boldsymbol{\theta})$ holds
  everywhere on $\mathcal{M}$ and $(\lambda, \beta)$ satisfies all normalization constraints, the
  minimizer over $\bigcirc_Q(\mathcal{M})$ and $\bigtriangledown_Q(\mathcal{M})$ need not be
  unique if $\int \lvert \log(\beta + L_{\mathbf{z}}(\boldsymbol{\theta})) \rvert\,\mathrm{d}Q(\boldsymbol{\theta}) = \infty$
  (equivalently $D_{\mathrm{KL}}(Q \Vert \bar{P}) = \infty$). Whenever
  $D_{\mathrm{KL}}(Q \Vert \bar{P}) = \infty$, every feasible measure attains objective $+\infty$,
  so both $Q$ and $\bar{P}$ (distinct whenever $L_{\mathbf{z}}$ is separable) are global
  minimizers. Note that the optimality inequality $\le$ itself still holds without finiteness.
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean)):
  - `Papers.arxiv_2410_02833.erratum2_nonuniqueness_of_klDiv_eq_top`: on `ℕ` with geometric probability
    measure $Q\{n\} = 2^{-(n+1)}$, $L(n) = \exp(2^{n+1})$, and $\beta = 0$, every parameter holds
    (`∀ θ, 0 < beta + L θ`, `IsType2Param Q L lam 0`), yet `klDiv Q (type2Measure Q L lam 0) = ⊤`
    and there exist distinct measures `P₁ ≠ P₂` minimizing over both `circleSet Q` and
    `triangleDownSet Q`.
- **Sharp amended theorems** ([`Type2Variational.lean`](Papers/arxiv_2410_02833/Type2Variational.lean)):
  - `Papers.arxiv_2410_02833.isType2CircleMinimizer_iff_eq_type2Measure` and
    `Papers.arxiv_2410_02833.isType2Minimizer_iff_eq_type2Measure` isolate the sharp uniqueness criterion
    `klDiv Q (type2Measure Q L lam beta) ≠ ⊤` (equivalently
    `Integrable (fun θ ↦ Real.log (beta + L θ)) Q` via `klDiv_Q_type2Measure_ne_top_iff`), with
    convenient sufficient versions `Papers.arxiv_2410_02833.isType2CircleMinimizer_iff_eq_type2Measure_of_integrable`
    and `Papers.arxiv_2410_02833.isType2Minimizer_iff_eq_type2Measure_of_integrable` under `Integrable L Q`,
    and the infinite-objective collapse theorem `Papers.arxiv_2410_02833.lintegralType2Obj_eq_top_of_klDiv_eq_top`.

---

### Note 3: Boundary Failure at $\lambda = \lambda^\star_{Q,\mathbf{z}}$ When $\int (L_{\mathbf{z}} - \delta^\star_{Q,\mathbf{z}})^{-1}\,\mathrm{d}Q < \infty$
- **Location**:
  - Section IV: Corollary 4.5 (unlabelled in source, lines 695–697);
  - Section V: Lemma 5.2 (lines 758–778);
  - Section VI: Lemma 6.5 (lines 974–982).
- **Mathematical issue**: When $\int (L_{\mathbf{z}} - \delta^\star_{Q,\mathbf{z}})^{-1}\,\mathrm{d}Q < \infty$,
  Lemma 4.2 yields $\mathcal{A}_{Q,\mathbf{z}} = [\lambda^\star_{Q,\mathbf{z}}, \infty)$
  with $\lambda^\star_{Q,\mathbf{z}} > 0$ and boundary value
  $\bar{K}_{Q,\mathbf{z}}(\lambda^\star_{Q,\mathbf{z}}) = -\delta^\star_{Q,\mathbf{z}}$:
  1. If $\delta^\star_{Q,\mathbf{z}} = 0$, Corollary 4.5 (lines 695–697) claims
     $\bar{K}_{Q,\mathbf{z}} > 0$ on all of $\mathcal{A}_{Q,\mathbf{z}}$, whereas at the endpoint
     $\lambda = \lambda^\star_{Q,\mathbf{z}}$ one has $\bar{K}_{Q,\mathbf{z}}(\lambda^\star_{Q,\mathbf{z}}) = 0$.
  2. In Lemma 5.2, at $\lambda = \lambda^\star_{Q,\mathbf{z}}$
     the upper bound $\lambda / (\delta^\star_{Q,\mathbf{z}} + \bar{K}_{Q,\mathbf{z}}(\lambda))$
     has denominator $0$ and the Radon–Nikodym derivative is $Q$-a.e. unbounded.
  3. In Lemma 6.5, the strict upper bound
     $R_{\mathbf{z}}(\bar{P}) < \lambda + \delta^\star_{Q,\mathbf{z}}$ fails at
     $\lambda = \lambda^\star_{Q,\mathbf{z}}$, where equality holds.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean), [`Examples.lean`](Papers/arxiv_2410_02833/Examples.lean)):
  - `Papers.arxiv_2410_02833.erratum3_boundary_example1_gamma` and `Papers.arxiv_2410_02833.ex1NormFun_half`: uses the
    paper's own Appendix T Example 1 ($\mathrm{Gamma}(3, 2)$ reference measure with
    $L(\theta) = \theta^2$), proving `deltaStar Q L = 0`, `invBoundaryLIntegral Q L = ENNReal.ofReal 2 < ⊤`,
    `lambdaStar Q L = 1 / 2 ∈ type2LambdaSet Q L`, `normFun Q L (1 / 2) = 0`,
    `expectedEmpiricalRisk L (type2Optimal Q L (1 / 2)) = 1 / 2 + deltaStar Q L`, and `∀ C, ¬ (∀ᵐ θ ∂Q, rnDeriv ≤ ENNReal.ofReal C)`.
- **Sharp amended theorems** ([`Normalization.lean`](Papers/arxiv_2410_02833/Normalization.lean), [`Asymptotics.lean`](Papers/arxiv_2410_02833/Asymptotics.lean), [`ExpectedRisk.lean`](Papers/arxiv_2410_02833/ExpectedRisk.lean)):
  - `Papers.arxiv_2410_02833.normFun_nonneg_of_deltaStar_eq_zero` ($0 \le \bar{K}_{Q,\mathbf{z}}(\lambda)$ on all of `type2LambdaSet Q L`),
    `Papers.arxiv_2410_02833.normFun_pos_of_deltaStar_eq_zero` ($0 < \bar{K}_{Q,\mathbf{z}}(\lambda)$ on `Set.Ioi (lambdaStar Q L)`),
    and `Papers.arxiv_2410_02833.normFun_pos_of_deltaStar_eq_zero_of_lambdaStar_eq_zero`.
  - `Papers.arxiv_2410_02833.div_normFun_add_le_div_deltaStar`, `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_bounds`
    (explicitly guarded by `lambdaStar Q L < lam`).
  - `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_add_deltaStar` (non-strict bound on all of
    `type2LambdaSet Q L`) and `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar_iff`
    (sharp equivalence `< ↔ lambdaStar Q L < lam`).

---

### Note 4: Minimum-Risk Level-Set Concentration Fails When $Q(\mathcal{L}^\star_{Q,\mathbf{z}}) = 0$
- **Location**: Section V, Lemma 5.5 (lines 852–866); also Appendix O, proof of Theorem 6.1 (lines 3654–3665).
- **Mathematical issue**: Lemma 5.5 claims that
  $\lambda^\star_{Q,\mathbf{z}} = 0$ implies
  $\lim_{\lambda \to 0^+} \bar{P}^{(Q)}_{\mathbf{z},\lambda}(\mathcal{L}^\star_{Q,\mathbf{z}}) = 1$.
  Whenever $Q(\mathcal{L}^\star_{Q,\mathbf{z}}) = 0$ (which frequently happens with $\lambda^\star_{Q,\mathbf{z}} = 0$, e.g., when $L_{\mathbf{z}}$ approaches $\delta^\star_{Q,\mathbf{z}}$ on a $Q$-null boundary with divergent integral $\int (L_{\mathbf{z}} - \delta^\star_{Q,\mathbf{z}})^{-1}\,\mathrm{d}Q = \infty$), absolute continuity $\bar{P}^{(Q)}_{\mathbf{z},\lambda} \ll Q$ forces $\bar{P}^{(Q)}_{\mathbf{z},\lambda}(\mathcal{L}^\star_{Q,\mathbf{z}}) = 0$ for every $\lambda$. Theorem 6.1 nevertheless holds unconditionally because concentration holds on every Rashomon sublevel set $\mathcal{L}_{\mathbf{z}}(\delta)$ with $\delta > \delta^\star_{Q,\mathbf{z}}$.
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean)):
  - `Papers.arxiv_2410_02833.erratum4_concentration_on_minRiskLevelSet_fails`: on `TauCeti.Probability.uniformMeasure 0 1`
    with $L(\theta) = \max(\theta, 0)$, one has `deltaStar Q L = 0`, `Q (minRiskLevelSet Q L) = 0`,
    `invBoundaryLIntegral Q L = ⊤`, and `lambdaStar Q L = 0`, yet
    `type2Optimal Q L lam (minRiskLevelSet Q L) = 0` for all `lam : ℝ`.
- **Sharp amended theorems** ([`Asymptotics.lean`](Papers/arxiv_2410_02833/Asymptotics.lean), [`ExpectedRisk.lean`](Papers/arxiv_2410_02833/ExpectedRisk.lean)):
  - Dichotomy: `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_ne_zero`
    (limit `1` when `Q (minRiskLevelSet Q L) ≠ 0`, which automatically implies `lambdaStar Q L = 0`) vs
    `Papers.arxiv_2410_02833.type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero` and
    `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_eq_zero`
    (identically `0` when `Q (minRiskLevelSet Q L) = 0`).
  - Unconditional sublevel concentration `Papers.arxiv_2410_02833.tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero`
    for every `delta > deltaStar Q L` when `lambdaStar Q L = 0`, proving `Papers.arxiv_2410_02833.exists_isDeltaEpsilonOptimal_type2Optimal` (Theorem 6.1) in full generality.

---

### Note 5: Omitted Prior-Integrability Hypotheses for Real-Valued Risk and Log-Risk Identities at $Q$
- **Location**:
  - Section VI: Lemma 6.3 (lines 934–944) and Corollary 6.4 (lines 959–966);
  - Section VII.A–B: Lemma 7.1 (lines 1254–1266), Jeffreys sensitivity identity (line 1341), and Corollary 7.3 (lines 1352–1359).
- **Mathematical issue**: While `L` and `logEmpiricalRiskFn Q L lam` are always integrable against the Type-II posterior $\bar{P}^{(Q)}_{\mathbf{z},\lambda}$ (for $\lambda > \lambda^\star_{Q,\mathbf{z}}$), the prior $Q$ itself need not integrate them:
  1. When $L \notin L^1(Q)$ (even if $D_{\mathrm{KL}}(Q \Vert \bar{P}) < \infty$), Bochner integration totalizes `expectedEmpiricalRisk L Q = 0` while $R_{\mathbf{z}}(\bar{P}) > 0$, falsifying $R_{\mathbf{z}}(\bar{P}) \le R_{\mathbf{z}}(Q)$ and $R_{\mathbf{z}}(Q) - R_{\mathbf{z}}(\bar{P}) \ge \lambda(\exp(D_{\mathrm{KL}}(Q \Vert \bar{P})) - 1)$.
  2. When $\log(\bar{K}_{Q,\mathbf{z}}(\lambda) + L_{\mathbf{z}}) \notin L^1(Q)$ (equivalently $D_{\mathrm{KL}}(Q \Vert \bar{P}) = \infty$), totalization gives `expectedLogEmpiricalRisk Q L lam Q = 0` and `(klDiv Q Pbar).toReal = 0`, falsifying Lemma 7.1 at $Q$, $\bar{R}_{Q,\mathbf{z},\lambda}(\bar{P}) \le \bar{R}_{Q,\mathbf{z},\lambda}(Q)$, and `sensitivityType2 Q L lam Q = jeffreys`.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean), [`Examples.lean`](Papers/arxiv_2410_02833/Examples.lean)):
  - `Papers.arxiv_2410_02833.erratum5_risk_inequalities_fail_without_integrable`: on `ℕ` with geometric `Q` and `L n = 2 ^ (n + 1)` (where `klDiv Q (type2Optimal Q L 3) ≠ ⊤` yet `¬ Integrable L Q`).
  - `Papers.arxiv_2410_02833.continuousWitness_expectedEmpiricalRisk_self_lt_type2Optimal`: continuous witness on `Gamma(3, 2)` (`continuousWitnessRisk θ = Real.exp (3 * θ)`).
  - `Papers.arxiv_2410_02833.erratum5_log_risk_identities_fail_without_klDiv_ne_top`: on `ℕ` with geometric `Q` and `L n = Real.exp (2 ^ (n + 1))` (where `¬ Integrable (logEmpiricalRiskFn Q L lam) Q` and `klDiv Q (type2Optimal Q L lam) = ⊤`).
- **Sharp amended theorems** ([`ExpectedRisk.lean`](Papers/arxiv_2410_02833/ExpectedRisk.lean), [`Asymmetry.lean`](Papers/arxiv_2410_02833/Asymmetry.lean)):
  - `Papers.arxiv_2410_02833.mul_exp_klDiv_sub_one_le`, `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_self`,
    and `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_eq_self_iff` (guarded by `Integrable L Q`).
  - `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_self_sub_klDiv_of_ne_top`,
    `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_self_sub_klDiv`,
    `Papers.arxiv_2410_02833.sensitivityType2_self_eq_jeffreys`, and
    `Papers.arxiv_2410_02833.expectedLogEmpiricalRisk_type2Optimal_le_self` (guarded by `klDiv Q Pbar ≠ ⊤` or `Integrable L Q`).

---

### Note 6: Omitted $\lambda$ Factor in `W`-Problem and False Value Equalities in Theorem 7.1
- **Location**: Section VII, the $W$-problem (lines 1088–1090), and Theorem 7.1 (lines 1111–1118 and lines 1130–1137).
- **Mathematical issue**:
  1. The $W$-problem (lines 1088–1090 and 1130–1137) writes $\int W_{Q,\mathbf{z},\lambda}\,\mathrm{d}P + D_{\mathrm{KL}}(Q \Vert P)$ without multiplying $D_{\mathrm{KL}}(Q \Vert P)$ by $\lambda$. Yet the Type-I solution $P^{(Q)}_{\mathbf{z},\lambda}$ matches the Type-II measure for `(W, lam)` (the proof of Theorem 7.1 uses $\lambda / (W + \bar{K})$); omitting $\lambda$ produces a different minimizer whenever $\lambda \neq 1$.
  2. Even with $\lambda$ restored, the minimum-value equalities in Theorem 7.1 fail in general: transforming the empirical risk via $V_{Q,\mathbf{z},\lambda}$ or $W_{Q,\mathbf{z},\lambda}$ equates the variational *minimizers* (under $0 \le \bar{K}_{Q,\mathbf{z}}(\lambda) + L_{\mathbf{z}}$ and finite KL, and using the strictly positive shift `invExpShiftedRiskFn` or real-valued `type2Obj` for $W$ because $W$ can be negative and clipped by `ENNReal.ofReal`), not the optimal objective values.
- **Lean counterexamples** ([`ErrataAsymmetry.lean`](Papers/arxiv_2410_02833/ErrataAsymmetry.lean)):
  - `Papers.arxiv_2410_02833.erratum6_missing_lambda_and_type2ToType1_value_mismatch`: on `Bool` with fair measure, `L b = if b then 1 else 0`, and `lam = 2`, showing failure of unit-coefficient `W`-optimality of `type1GibbsOf Q L 2` and strict inequality in the first optimal-value equality of Theorem 7.1 (both extended and real).
  - `Papers.arxiv_2410_02833.erratum6_type1ToType2_value_mismatch`: on `Bool` with `L b = if b then 40 else 0` and `lam = 2`, showing strict inequality in the second optimal-value equality of Theorem 7.1 both without and with the missing factor `λ`.
- **Sharp amended theorems** ([`Asymmetry.lean`](Papers/arxiv_2410_02833/Asymmetry.lean)):
  - `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2CircleMinimizer`,
  - `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2Minimizer`,
  - `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_le`,
  - `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_eq_iff`,
  - `Papers.arxiv_2410_02833.isType2Minimizer_invExpShiftedRiskFn_iff_isType1Minimizer`, and
  - `Papers.arxiv_2410_02833.support_type1GibbsOf_eq_support_type2Optimal`.

---

### Note 7: Sign discrepancies and Dropped Risk-Difference Term in Cross-Regularization Identities
- **Location**: Section VII.B, Lemma 7.4 (lines 1369–1382), Corollary 7.5 (lines 1396–1419), and Appendix S (lines 3881–4027).
- **Mathematical issue**: Subtracting the Type-I identity ($\frac{1}{\lambda} R_{\mathbf{z}}(P_\lambda) + D_{\mathrm{KL}}(P_\lambda \Vert Q) = -K_{Q,\mathbf{z}}(-\lambda^{-1})$) from the Type-II identity ($\bar{R}_{Q,\mathbf{z},\alpha}(\bar{P}_\alpha) + D_{\mathrm{KL}}(\bar{P}_\alpha \Vert Q) = \log \alpha$) does not eliminate the empirical-risk expectations. Setting $\Delta := \bar{R}_{Q,\mathbf{z},\alpha}(\bar{P}_\alpha) - \lambda^{-1} R_{\mathbf{z}}(P_\lambda)$, the true KL difference is
  $D_{\mathrm{KL}}(P_\lambda \Vert Q) - D_{\mathrm{KL}}(\bar{P}_\alpha \Vert Q) = -(\log \alpha + K_{Q,\mathbf{z}}(-\lambda^{-1})) + \Delta$.
  Likewise, both sensitivity identities in Corollary 7.5 invert the sign of $\log\alpha + K_{Q,\mathbf{z}}(-\lambda^{-1})$ and drop $\Delta$, and Appendix S subtracts rather than adds the two identities—whereas their *sum* $\lambda^{-1} S_{Q,\lambda}(\mathbf{z}, \bar{P}_\alpha) + \bar{S}_{Q,\alpha}(\mathbf{z}, P_\lambda)$ cancels all $\log\alpha$, $K_{Q,\mathbf{z}}(-\lambda^{-1})$, and $\Delta$ terms to equal the symmetrized Jeffreys divergence $D_{\mathrm{KL}}(\bar{P}_\alpha \Vert P_\lambda) + D_{\mathrm{KL}}(P_\lambda \Vert \bar{P}_\alpha)$.
- **Lean counterexample** ([`ErrataAsymmetry.lean`](Papers/arxiv_2410_02833/ErrataAsymmetry.lean)):
  - `Papers.arxiv_2410_02833.erratum7_cross_regularization_identities_fail`: on `Bool` with fair measure,
    `L b = if b then 1 else 0`, `lam = 1`, `alpha = 8`, giving a counterexample to all four literal equations simultaneously.
- **Sharp amended theorems** ([`Asymmetry.lean`](Papers/arxiv_2410_02833/Asymmetry.lean)):
  - `Papers.arxiv_2410_02833.klDiv_type1GibbsOf_sub_klDiv_type2Optimal`,
  - `Papers.arxiv_2410_02833.inv_mul_sensitivityType1_add_sensitivityType2`,
  - `Papers.arxiv_2410_02833.sensitivityType2_type1GibbsOf`, and
  - `Papers.arxiv_2410_02833.inv_mul_sensitivityType1_type2Optimal`.

---

### Note 8: Lipschitz Step and Missing Positivity/Domination Hypotheses in Appendix A
- **Location**: Appendix A, Lemma 9.1 (lines 1543–1659, specifically line 1593).
- **Mathematical issue**:
  1. Appendix A (line 1593) asserts that $f(x) = -\log x$ is globally Lipschitz on
     $(0, \infty)$ merely because it is strictly convex and differentiable (in fact $\lvert f'(x) \rvert = 1/x \to \infty$ as $x \to 0^+$).
  2. Lemma 9.1 claims differentiability at $0$ of
     $\hat{r}(\alpha) = \int -\log(g + \alpha h)\,\mathrm{d}Q$ for *arbitrary* nonnegative $Q$-integrable $g, h$. When $g = 0$ on a positive-measure set (e.g., $g = 0, h = 1$), $\hat{r}(0) = 0$ by totalized $\log 0 = 0$ while $\hat{r}(\alpha) \to +\infty$ as $\alpha \to 0^+$. Even when $g > 0$ everywhere and $-\log \circ g \in L^1(Q)$ (e.g., $g(\theta) = \theta$ on $(0, 1]$ under uniform Lebesgue measure and $h = 1$), right-hand difference quotients satisfy $\alpha^{-1}(\hat{r}(\alpha) - \hat{r}(0)) \le \frac{1}{2}\log \alpha \to -\infty$ as $\alpha \to 0^+$, so neither two-sided nor right-hand differentiability holds.
  3. Reconstructing Appendix B (Lemma 3.1) only needs differentiation at $0$ when $g$ is bounded away from $0$ a.e. (for one-sided perturbations $h \ge 0$) or under ratio domination $\lvert h \rvert \le C g$ a.e. (for two-sided perturbations).
- **Lean counterexamples** ([`AppALeibniz.lean`](Papers/arxiv_2410_02833/AppALeibniz.lean)):
  - `Papers.arxiv_2410_02833.erratum8_negLog_not_lipschitzOnWith_Ioi`: disproves `∃ C, LipschitzOnWith C (fun x ↦ -Real.log x) (Set.Ioi 0)`.
  - `Papers.arxiv_2410_02833.erratum8_diffZero_boundary_zero_fails`: Dirac boundary witness ($g = 0, h = 1$).
  - `Papers.arxiv_2410_02833.erratum8_diffZero_fails_on_uniform`: strictly positive, `log`-integrable witness on `TauCeti.Probability.uniformMeasure 0 1` ($g(\theta) = \mathbf{1}_{\theta \le 0} + \theta \mathbf{1}_{\theta > 0}$, $h = 1$).
- **Sharp amended theorems** ([`AppALeibniz.lean`](Papers/arxiv_2410_02833/AppALeibniz.lean)):
  - Two-sided: `Papers.arxiv_2410_02833.hasDerivAt_integral_negLog_add_mul` (under finite measure `Q`, `0 <ᵐ[Q] g`, `Integrable (-Real.log ∘ g) Q`, and `∃ C ≥ 0, ∀ᵐ θ ∂Q, |h θ| ≤ C * g θ`).
  - Right-hand (`Set.Ici 0`): `Papers.arxiv_2410_02833.hasDerivWithinAt_integral_negLog_add_mul_Ici` (under `∃ c > 0, ∀ᵐ θ ∂Q, c ≤ g θ`, `Integrable (-Real.log ∘ g) Q`, `0 ≤ᵐ[Q] h`, and `Integrable h Q`).

---

### Minor Source Edge Cases and Notation Typos

1. **Appendix T, Example 1 (line 4140)** ([`Examples.lean`](Papers/arxiv_2410_02833/Examples.lean)):
   After proving $\bar{K}_{Q,\mathbf{z}}(1/2) = 0$ and $-\delta^\star_{Q,\mathbf{z}} = 0 \in \mathcal{C}_{Q,\mathbf{z}}$, the text inaccurately writes $\mathcal{A}_{Q,\mathbf{z}} = (0, \infty)$; the true regularization domain is `[1 / 2, ∞)` (`Papers.arxiv_2410_02833.ex1Type2LambdaSet_eq`).
2. **Section VII.C (lines 1444–1449)** ([`MnistSimulation.lean`](Papers/arxiv_2410_02833/MnistSimulation.lean)):
   The binary classifier $f(\boldsymbol{\theta}, x)$ leaves the hyperplane $(x\mathbf{W})\boldsymbol{\theta} = 0$ unspecified. We assign the complementary label branch on the hyperplane and prove that `{θ | dotProduct (pcaProject W x) θ = 0}` has `mnistModelRefMeasure`-measure `0` whenever `pcaProject W x ≠ 0` (`Papers.arxiv_2410_02833.mnistClassifier_hyperplane_measure_zero`).
3. **Appendix U (lines 4530, 4543, 4614–4620)** ([`MnistSimulation.lean`](Papers/arxiv_2410_02833/MnistSimulation.lean)):
   - Line 4530 omits the ellipsis in $\{a_w, \dots, a_w + 3\} \times \{b_h, \dots, b_h + 3\}$ (`Papers.arxiv_2410_02833.hogCellPixel`).
   - Line 4543 mixes degree intervals $[20(n-1), 20n)$ with $\arctan$ (radians in $(-\pi/2, \pi/2)$); formalized literally in `Papers.arxiv_2410_02833.hogInBin` and flagged.
   - Lines 4616–4620 repeat cell indices `(2, 1)` directly after `(1, 1)`; `Papers.arxiv_2410_02833.hogFeatureEquiv` indexes all `36 × 4 × 9 = 1296` block-cell-bin coordinates bijectively.
4. **Appendix U PCA (line 4634) & MNIST global Type-II condition** ([`MnistSimulation.lean`](Papers/arxiv_2410_02833/MnistSimulation.lean)):
   - Sample covariance scaling $(n - 1)^{-1}$ requires `1 < n` for positive semidefiniteness (`Papers.arxiv_2410_02833.pcaCovarianceMatrix_posSemidef`).
   - Since `mnistEmpiricalRisk W z` is globally bounded in `[0, 1]`, ancillary Type-II optimality on `circleSet` holds for all `lam > lambdaStar` (`Papers.arxiv_2410_02833.mnistType2_isType2CircleMinimizer`), and global `IsType2Minimizer` optimality over `triangleDownSet` holds unconditionally for all feasible `1 ≤ lam` (`Papers.arxiv_2410_02833.mnistType2_isType2Minimizer`, matching Note 1).

## Source & Attribution

- **Title**: *Asymmetry of the Relative Entropy in the Regularization of Empirical Risk Minimization*
- **Author(s)**: Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor
- **Copyright**: Copyright © 2025 Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02833 (`arXiv:2410.02833v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Canonical Layer Design

This formalization covers all definitions, theorems, lemmas, corollaries, Sections II–VII, and
Appendices A–U of `arXiv:2410.02833`, built directly on canonical Layer 1–3 mathematical types:

- **Canonical Layer 1–3 carriers throughout**:
  - Optimization domains `triangleUpSet Q`, `triangleDownSet Q`, and `circleSet Q` over arbitrary
    `MeasurableSpace M` using `MeasureTheory.Measure M`, `IsProbabilityMeasure`, and
    `Measure.AbsolutelyContinuous` (`≪`), with `InformationTheory.klDiv` and `Measure.rnDeriv` /
    `Measure.llr`.
  - Type-I Gibbs baseline (`cumulantGenFun`, `type1GibbsOf`) built directly on
    `PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy` (`gibbsPartition`, `logPartition`,
    `helmholtzFreeEnergy`, `gibbsMeasure`, `IsGibbsMinimizer`) and
    `TauCeti.InformationTheory.KullbackLeibler.{Tilted,ChangeOfReference,Finite}`.
  - Worked continuous and finite examples (`Gamma(3, 2)` and uniform `[0, 1]` / `[-50, 50]^2`)
    built directly on `ProbabilityTheory.gammaMeasure`, `TauCeti.Probability.uniformMeasure`,
    `TauCeti.Probability.Distributions.{Gamma,Uniform}`, and `Measure.pi`.
  - MNIST / HOG / PCA instantiation (`MnistSimulation.lean`) built on concrete `Fin 28 → Fin 28 → ℝ`
    grayscale images, `Fin 1296 → ℝ` HOG feature vectors (`hogFeatureEquiv`), sample covariance
    `Matrix (Fin d) (Fin d) ℝ`, and Mathlib's genuine Hermitian spectral theorem
    (`Matrix.IsHermitian.eigenvectorBasis`, `eigenvalues₀`, `PosSemidef.eigenvalues_nonneg`).
- **Two-regime extended vs. real totalization safety**: Variational problems (`lintegralType1Obj`,
  `lintegralType2Obj`) operate in `ℝ≥0∞` using `MeasureTheory.lintegral`, preventing silent Bochner
  totalization of `∞`-risk or `∞`-KL measures; real-valued identities explicitly require `Integrable`
  or `klDiv ≠ ⊤` whenever evaluated at `Q`, while proving unconditional integrability and finite
  KL on $\bar{P}^{(Q)}_{\mathbf{z},\lambda}$ itself whenever $\lambda > \lambda^\star_{Q,\mathbf{z}}$.

## Layer 3 Infrastructure Reused

| Layer 2/3 Package | Key Imported Declarations | Usage in Paper |
|:--- |:--- |:--- |
| `PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy` | `gibbsPartition`, `logPartition`, `helmholtzFreeEnergy`, `gibbsMeasure`, `IsGibbsMinimizer`, `klDiv_gibbsMeasure_ne_top_iff` | Type-I Gibbs posterior optimality/uniqueness (`Basic.lean`), `V_{Q,z,λ}` equivalence & `sensitivityType2` (`Asymmetry.lean`) |
| `TauCeti.InformationTheory.KullbackLeibler.*` | Reference-change & tilted KL lemmas, finite `klDiv` sum formula | `type2Obj` variational Bregman identity (`Type2Variational.lean`), finite counterexamples (`Errata.lean`) |
| `TauCeti.MeasureTheory.Measure.Support` | `support_withDensity`, `support_gammaMeasure`, `support_uniformMeasure` | Support collapse $\mathrm{supp}\,\bar{P} = \mathrm{supp}\,Q = \mathrm{supp}\,P$ (`Basic.lean`, `Type2Variational.lean`, `Examples.lean`, `MnistSimulation.lean`) |
| `TauCeti.Probability.Distributions.*` | `gammaMeasure`, `integral_inv_pow_gammaMeasure`, `uniformMeasure` | Appendix T Examples 1–2 (`Examples.lean`), Section VII.C MNIST prior (`MnistSimulation.lean`), Formalization notes 3/4/8 (`Errata.lean`, `AppALeibniz.lean`) |

## Paper Modules (`Papers/arxiv_2410_02833/`)

*(All paper declarations live in `namespace Papers.arxiv_2410_02833`.)*

| Module | LOC | Source Scope | Key Declarations |
|:--- | ---: |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2410_02833/Basic.lean) | 877 | Sec. II (`L168–365`, Def. 2.1–2.2, Lemma 2.1) | `empiricalRiskFn`, `ermMinimizerSet`, `sublevelRiskSet`, `expectedEmpiricalRisk`, `lintegralEmpiricalRisk`, `IsDeltaEpsilonOptimal`, `triangleUpSet`, `triangleDownSet`, `circleSet`, `IsSeparableRisk`, `cumulantGenFun`, `type1GibbsOf`, `IsType1Minimizer`, `sensitivityType1` |
| [`Type2Variational.lean`](Papers/arxiv_2410_02833/Type2Variational.lean) | 999 | Sec. III & App. B–C (`L366–513`, `L1673–2060`, Theorem 3.1, Lemma 3.1–3.2, Corollary 3.3) | `type2Density`, `type2Measure`, `IsType2Param`, `lintegralType2Obj`, `type2Obj`, `isType2CircleMinimizer_type2Measure`, `isType2Minimizer_type2Measure`, `isType2Minimizer_iff_eq_type2Measure`, `sInf_lintegralType2Obj_triangleDownSet_eq_circleSet` |
| [`Normalization.lean`](Papers/arxiv_2410_02833/Normalization.lean) | 1,363 | Sec. IV & App. D–F (`L514–726`, `L2062–2473`, Lemma 4.1–4.2, Corollary 4.3–4.5, Lemma 4.6) | `deltaStar`, `minRiskLevelSet`, `type2LambdaSet`, `type2BetaSet`, `normFunInv`, `normFun`, `normFunOrderIso`, `type2Optimal`, `lambdaStar`, `invBoundaryLIntegral`, `type2BetaSet_eq`, `type2LambdaSet_eq`, `convex_type2LambdaSet`, `normFun_nonneg_of_deltaStar_eq_zero`, `normFun_pos_of_deltaStar_eq_zero`, `tendsto_normFun_nhdsWithin_lambdaStar`, `tendsto_normFun_atTop` |
| [`Asymptotics.lean`](Papers/arxiv_2410_02833/Asymptotics.lean) | 771 | Sec. V & App. G–K (`L727–878`, `L2474–3254`, Lemma 5.1–5.5) | `ae_prod_rnDeriv_type2Optimal_anti`, `ae_rnDeriv_type2Optimal_bounds`, `ae_tendsto_rnDeriv_type2Optimal_atTop`, `ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_lambdaStar`, `tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_ne_zero`, `tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_eq_zero`, `tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero` |
| [`ExpectedRisk.lean`](Papers/arxiv_2410_02833/ExpectedRisk.lean) | 653 | Sec. VI & App. L–P (`L879–1081`, `L3255–3697`, Lemma 6.1–6.6, Corollary 6.4, 6.7, Theorem 6.1) | `expectedEmpiricalRisk_type2Optimal`, `continuousOn_expectedEmpiricalRisk_type2Optimal`, `strictMonoOn_expectedEmpiricalRisk_type2Optimal_iff`, `mul_exp_klDiv_sub_one_le`, `expectedEmpiricalRisk_type2Optimal_le_self`, `deltaStar_le_expectedEmpiricalRisk_type2Optimal`, `expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar_iff`, `normFun_le_self`, `exists_isDeltaEpsilonOptimal_type2Optimal` |
| [`Asymmetry.lean`](Papers/arxiv_2410_02833/Asymmetry.lean) | 1,082 | Sec. VII.A–B & App. Q–S (`L1082–1425`, `L3698–4042`, Theorem 7.1, Lemma 7.1–7.4, Corollary 7.3, 7.5) | `logEmpiricalRiskFn`, `invExpEmpiricalRiskFn`, `invExpShiftedRiskFn`, `isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2Minimizer`, `type2Obj_invExpEmpiricalRiskFn_le`, `isType2Minimizer_invExpShiftedRiskFn_iff_isType1Minimizer`, `support_type1GibbsOf_eq_support_type2Optimal`, `expectedLogEmpiricalRisk`, `sensitivityType2`, `sensitivityType2_self_eq_jeffreys`, `klDiv_type1GibbsOf_sub_klDiv_type2Optimal`, `inv_mul_sensitivityType1_add_sensitivityType2`, `sensitivityType2_type1GibbsOf`, `inv_mul_sensitivityType1_type2Optimal` |
| [`Examples.lean`](Papers/arxiv_2410_02833/Examples.lean) | 902 | App. T (`L4043–4452`, Examples 1–3) + continuous witness | `ex1RefMeasure`, `ex1Risk`, `ex1Type2LambdaSet_eq`, `ex1NormFun_half`, `ex2Risk`, `ex2InvBoundaryLIntegral_eq_top`, `ex3Risk`, `ex3NormFun`, `ex3WitnessMeasure`, `continuousWitnessRisk`, `continuousWitness_expectedEmpiricalRisk_self_lt_type2Optimal` |
| [`MnistSimulation.lean`](Papers/arxiv_2410_02833/MnistSimulation.lean) | 783 | Sec. VII.C & App. U (`L1426–1522`, `L4453–4675`) | `mnistModelRefMeasure`, `hogGradW`, `hogGradH`, `hogMag`, `hogOrientation`, `hogCellHist`, `hogBlockNormHist`, `hogFeatureVector`, `pcaSampleMean`, `pcaCovarianceMatrix`, `pcaTopTwoMatrix`, `pcaProject`, `mnistClassifier`, `mnistClassifier_hyperplane_measure_zero`, `mnistEmpiricalRisk`, `mnistType1_wellPosed`, `mnistType2_isType2CircleMinimizer`, `mnistType2_isType2Minimizer` |
| [`Errata.lean`](Papers/arxiv_2410_02833/Errata.lean) | 904 | Formalization notes 1–5 counterexamples | `erratum1_type2Minimizer_fails_without_global_nonneg`, `erratum2_nonuniqueness_of_klDiv_eq_top`, `erratum3_boundary_example1_gamma`, `erratum4_concentration_on_minRiskLevelSet_fails`, `erratum5_risk_inequalities_fail_without_integrable`, `erratum5_log_risk_identities_fail_without_klDiv_ne_top` |
| [`ErrataAsymmetry.lean`](Papers/arxiv_2410_02833/ErrataAsymmetry.lean) | 651 | Formalization notes 6–7 counterexamples | `erratum6_missing_lambda_and_type2ToType1_value_mismatch`, `erratum6_type1ToType2_value_mismatch`, `erratum7_cross_regularization_identities_fail` |
| [`AppALeibniz.lean`](Papers/arxiv_2410_02833/AppALeibniz.lean) | 469 | App. A (`L1541–1659`, Lemma 9.1, Note 8) | `erratum8_negLog_not_lipschitzOnWith_Ioi`, `erratum8_diffZero_boundary_zero_fails`, `erratum8_diffZero_fails_on_uniform`, `hasDerivAt_integral_negLog_add_mul`, `hasDerivWithinAt_integral_negLog_add_mul_Ici` |
| [`Papers/arxiv_2410_02833.lean`](Papers/arxiv_2410_02833/) | 85 | Umbrella | Re-exports all 11 paper modules |
| **Total** | **9,539** | Sections II–VII + Appendices A–U | **12 `.lean` files (11 leaves + 1 umbrella)** |

## Reproducing Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2410_02833'
```
