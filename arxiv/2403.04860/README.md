# Lean 4 Formalization: *The stochastic Ravine accelerated gradient method with general extrapolation coefficients* (`arXiv:2403.04860v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient method with general extrapolation coefficients"* (`arXiv:2403.04860v2`, `main.tex`).

## Formalization Notes

The notes below record the verified statement discrepancies encountered while formalizing `main.tex` (`arXiv:2403.04860v2`) in Lean 4, together with compiling counterexamples on genuine mathematical carriers and the exact resolutions formalized in `Papers/arxiv-2403.04860/`.

---

### 1. Theorem 2 (`main.tex` line 625): missing `1 -` in the extrapolation coefficient

- **Compiled source statement (`main.tex` line 625)**: Theorem 2 states that the high-resolution ODE with step size $h = \sqrt{s}$ of the Ravine method $\mathrm{(RAG)}_{\gamma_k}$ is obtained with $\gamma_k = h\gamma((k+1)h)$.
- **Note**: The proof itself (lines 644 and 726) sets $\gamma_k = 1 - h\gamma((k+1)h)$, matching the commented display on line 632. With the literal statement coefficient $\gamma_k = h\gamma((k+1)h)$, the normalized discrete Ravine operator diverges as $2/h$ when $h \to 0^+$, so its difference from the high-resolution ODE fails to be $\mathcal{O}(h^2)$.
- **Formal counterexample**: `Papers.arxiv_2403_04860.not_isBigO_ravineDiscreteNormOp_of_literal_gamma` in [HighResolutionODE.lean](Papers/arxiv_2403_04860/HighResolutionODE.lean) constructs an explicit counterexample on $H = \mathbb{R}$ with $f(y) = \frac{1}{2}y^2$, $\gamma \equiv 1$, and $Y = \mathrm{id}$.
- **Resolution**: `Papers.arxiv_2403_04860.ravine_highResolution_ode_isBigO` formalizes Theorem 2 with the proof's intended coefficient $\gamma_h = 1 - h\gamma(t)$ and proves the full $\mathcal{O}(h^2)$ approximation to the high-resolution ODE.

---

### 2. Equation `(32)` (`main.tex` line 1530): factor `(2 - h^2 L)` instead of `(1 - h^2 L)` in `\min_X R(X, Y)`

- **Compiled source display (`main.tex` lines 1528–1541, proof of Theorem 5)**: Following the minimization of $R(X, Y)$ at $\bar{X} = (1 - h^2 L) Y$ (lines 1521–1526), equation `(32)` writes
  $$\min_X R(X, Y) = \frac{h^4 t_{k+1}}{2}\bigl((t_{k+1} - 1)(2 - h^2 L) - 1\bigr)\|Y\|^2,$$
  and lines 1536 and 1541 reuse the factor $(2 - h^2 L)$ before bounding it below on line 1542 by $t_{k+1} - 2$.
- **Note**: Expanding lines 1524–1526 algebraically yields $(1 - h^2 L)$ in place of $(2 - h^2 L)$. Because $h^2 \in (0, 1/L]$ only guarantees $1 - h^2 L \geq 0$, the literal $(2 - h^2 L)$ formula overstates $\min_X R(X, Y)$ whenever $h^2 L \in (0, 1]$ and $t_{k+1} > 1$.
- **Formal counterexample**: `Papers.arxiv_2403_04860.not_forall_ravineGradQuadForm_ge_literal` in [RavineGradientRate.lean](Papers/arxiv_2403_04860/RavineGradientRate.lean) provides a counterexample to the literal $(2 - h^2 L)$ lower bound on every nontrivial real inner product space under all standing hypotheses ($h = 1$, $L = 1$, $\alpha_j \equiv \frac{2}{3}$, $k = 1$, $X = 0$, and $Y \neq 0$, where the literal formula gives $4\|Y\|^2$ while $R(0, Y) = \frac{3}{2}\|Y\|^2$).
- **Resolution**: `Papers.arxiv_2403_04860.ravineGradQuadForm_min_apply` and `Papers.arxiv_2403_04860.ravineGradQuadForm_ge` prove the exact minimum value and global lower bound with the true factor $(1 - h^2 L)$. Theorem 5 itself (`srag_ae_summable_extrapWeight_sq_norm_gradient_sq` and its variable-step generalization `srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep`) holds in full for all $s \in (0, 1/L]$ without any additional hypotheses: at $1 - h^2 L \geq 0$ the $(t_{k+1} - 1)(1 - h^2 L) - 1 \geq -1$ estimate keeps the nonnegative damping needed for the telescoping Lyapunov argument (`t_{k+1}^2` on line 1544 cancels via the Baillon–Haddad co-coercivity bound).

---

### 3. Theorem 3(i) (`main.tex` lines 847–854 and 983–985): Fubini–Tonelli deduction under `(K_2)` and LHS typo `s_k^2 t_k^2`

- **Compiled source statement and proof (`main.tex` lines 853 and 983–985)**: Theorem 3(i) asserts that under $(K_2)$ (namely $\mathbb{E}[e_k \mid \mathscr{F}_k] = 0$ and $\sum_{k} s_k^2 t_k^2 \mathbb{E}[\|e_k\|^2 \mid \mathscr{F}_k] < +\infty$ almost surely),
  $$\mathbb{E}[f(x_k) - \min f] \leq \frac{s_1 t_1^2 \mathbb{E}[f(x_0) - \min f] + \frac{1}{2}\mathbb{E}[\mathrm{dist}(x_0, S)^2] + 4\sum_{i=1}^{+\infty} s_i^2 t_i^2 \mathbb{E}[\|e_i\|^2]}{s_k t_k^2},$$
  and lines 983–985 invoke Fubini–Tonelli with $(K_2)$ to conclude $\sum_{i=1}^{+\infty} s_i^2 t_i^2 \mathbb{E}[\|e_i\|^2] < +\infty$ (line 983 also prints $s_k^2 t_k^2 \mathbb{E}[f(x_k) - \min f]$ on the left-hand side where $s_k t_k^2$ is intended).
- **Note**: Condition $(K_2)$—and even the stronger condition $(K_2^+)$ ($\sum_k s_k t_k \sigma_k < +\infty$ almost surely)—only constrains the random pathwise sum almost surely; it does not imply $\mathbb{E}\bigl[\sum_{k} s_k^2 t_k^2 \sigma_k^2\bigr] < +\infty$, because $\sum_k s_k^2 t_k^2 \mathbb{E}[\|e_k\|^2]$ can diverge while every sample path has only finitely many nonzero conditional variances.
- **Formal counterexample**: `Papers.arxiv_2403_04860.exists_satisfiesK2Plus_not_summable_expectation_norm_sq` in [CounterexampleAndWitness.lean](Papers/arxiv_2403_04860/CounterexampleAndWitness.lean) constructs a probability space $(\Omega, \mu)$ ($\Omega = \mathbb{N} \times \mathrm{Bool}$), objective $f(x) = \frac{1}{2}(x - 1)^2$ ($L = 1$), constant step size $s_k \equiv 1$, extrapolation $\alpha_k \equiv 0$ ($t_k \equiv 1$), the canonical `(SNAG)` filtration `snagCanonicalFiltration`, and martingale-difference errors $e_k$ supported on $\{\omega_1 = k\}$ with values $\pm 2^k$ (each atom having probability $2^{-(k+2)}$). All hypotheses of Theorem 3—including $(K_0)$, $(K_1^+)$ ($m = 0$), and strengthened $(K_2^+)$ (hence $(K_2)$)—hold, yet:
  1. $\sum_{i} s_i^2 t_i^2 \mathbb{E}[\|e_i\|^2]$ diverges (with $\mathbb{E}[\|e_k\|^2] = 2^k$);
  2. $\mathbb{E}[f(x_{k+1}) - \min f] = 2^{k-1}$ diverges exponentially, so $\mathbb{E}[f(x_k) - \min f]$ is not $\mathcal{O}(1 / (s_k t_k^2))$.
- **Resolution**:
  - `Papers.arxiv_2403_04860.snag_suboptimality_isBigO_and_expectation_le` ([StochasticNesterov.lean](Papers/arxiv_2403_04860/StochasticNesterov.lean)) proves unconditionally under `(K_2)` the almost-sure $\mathcal{O}(1/(s_k t_k^2))$ suboptimality rate, the finite-sum $\mathbb{R}$-valued expectation bound up to index $k$, and the unconditional $\mathbb{R}_{\geq 0}^\infty$-valued infinite-series expectation bound.
  - `Papers.arxiv_2403_04860.snag_expectation_le_tsum` proves the $\mathbb{R}$-valued infinite-series bound under the explicit variance-summability assumption $\sum_{i=0}^\infty s_{i+1}^2 t_{i+1}^2 \mathbb{E}[\|e_{i+1}\|^2] < +\infty$.
  - Claims `(ii)` and `(iii)` of Theorem 3 (`snag_summable_and_isLittleO` and `snag_ae_tendsto_toWeakSpace`), as well as Theorems 4, 5 and Corollaries 1–3, do not use the expectation rate and hold verbatim under the stated hypotheses.

## Source & Attribution

- **Title**: *The stochastic Ravine accelerated gradient method with general extrapolation coefficients*
- **Author(s)**: Hedy Attouch, Jalal Fadili, Vyacheslav Kungurtsev
- **Copyright**: Copyright © 2024 Hedy Attouch, Jalal Fadili, Vyacheslav Kungurtsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04860 (`arXiv:2403.04860v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem, lemma, proposition, and corollary in `Papers/arxiv-2403.04860/` and its upstream dependencies (`Mathlib`, `TauCeti`, and `PaperLib.Probability.StochasticApproximation.RobbinsSiegmund`) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.
- **Compiled Scope**: All 15 core mathematical items (definitions, lemmas, propositions, theorems, and corollaries), all formally stated remark identities, and the geometric trajectories illustrated in Figure 1 of `main.tex` (`arXiv:2403.04860v2`) are formalized in `namespace Papers.arxiv_2403_04860`.
- **Statement Discrepancies**: Three discrepancies in `arXiv:2403.04860v2`—a missing `1 -` in the statement of Theorem 2, a `(2 - h^2 L)` typo for `(1 - h^2 L)` in eq. `(32)`, and a non-valid Fubini–Tonelli deduction in Theorem 3(i)—are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
- **Intended-Domain Joint Non-Vacuity**: [`srag_joint_nonvacuity_witness`](Papers/arxiv_2403_04860/CounterexampleAndWitness.lean) instantiates a canonical `(SRAG)` probability space, objective `f(x) = \frac{1}{2}(x - 1)^2` (`L = 1`), strictly decreasing step size `s_k = \frac{1}{2} + \frac{1}{2(k+1)}` (`\inf_k s_k = \frac{1}{2} > 0`), and non-degenerate martingale-difference noise jointly satisfying all hypotheses and conclusions of Section 5 (`srag_cor_one_sub_div`, `srag_cor_div_add`, `srag_cor_one_sub_div_rpow`, and `srag_cor_const`).

## Module Map

- [Papers/arxiv-2403.04860.lean](Papers/arxiv_2403_04860/): public umbrella exporting all 12 leaf modules.
- [SmoothConvex.lean](Papers/arxiv_2403_04860/SmoothConvex.lean): standing assumption `(H)` (`IsConvexLSmoothMin`), metric projection onto `argmin f` (`projArgmin`), Baillon–Haddad co-coercivity, extended descent lemma (`extended_descent_le`), linearly tilted objectives (`tiltedObj`), and quadratic witness.
- [FilteredMartingale.lean](Papers/arxiv_2403_04860/FilteredMartingale.lean): filtered nonnegative sequence spaces `\ell_+(ℱ)`, `\ell^p_+(ℱ)`, `\ell^p_+`, Robbins–Siegmund convergence (`robbins_siegmund_ae_summable_and_tendsto`), conditional second-moment summability (`ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable`), and conditional inner-product vanishing.
- [WeakOpial.lean](Papers/arxiv_2403_04860/WeakOpial.lean): deterministic Opial lemma (`existsUnique_mem_and_tendsto_toWeakSpace_of_exists_tendsto_norm`) and separable-Hilbert stochastic Opial weak convergence (`ae_exists_measurable_argmin_tendsto_toWeakSpace`).
- [AlgorithmEquivalence.lean](Papers/arxiv_2403_04860/AlgorithmEquivalence.lean): deterministic `(NAG)`/`(RAG)` equivalence (`IsNAGSeq.isRAGSeq`, `IsRAGSeqZero.isNAGSeq`, `IsRAGSeq.nag_of_two_le`), stochastic `(SNAG)`/`(SRAG)` rollouts (`snagGenIter`, `snagIter`, `sragState`, `sragIterY`, `sragIterW`), pathwise identification (`srag_to_snagGenIter_succ`, `sragIterY_eq_snagExtrap`), zero-objective identity, and discrete velocity `ravineVel`.
- [HighResolutionODE.lean](Papers/arxiv_2403_04860/HighResolutionODE.lean): Section 3 dynamic tuning, implicit discretization equivalence, proximal step characterization, discrete second-order Ravine equations, `O(h^2)` high-resolution ODE theorem (`ravine_highResolution_ode_isBigO`), viscosity identity (`remark_ravine_viscosity_coeff`), and Note #1 counterexample (`not_isBigO_ravineDiscreteNormOp_of_literal_gamma`).
- [ExtrapolationDefs.lean](Papers/arxiv_2403_04860/ExtrapolationDefs.lean): extrapolation weights `extrapWeight`, inverse identity, deterministic parameter conditions `(K_0)`, `(K_1)`, `(K_1^+)` (with thresholded `From` forms), growth bounds `t_{k+1} ≤ t_k + 1 ≤ 2 t_k`, conditional noise variance/std (`condNoiseVar`, `condNoiseStd`), conditions `(K_2)` and `(K_2^+)`, `L²`/adaptedness propagation, and canonical filtrations (`snagCanonicalFiltration`, `sragCanonicalFiltration`).
- [ParameterClasses.lean](Papers/arxiv_2403_04860/ParameterClasses.lean): automatic divergence `not_summable_extrapWeight_succ_div_sq`, special class (`SatisfiesSpecialClass`, `SatisfiesSpecialClass.extrapWeight_succ_le`, `extrapWeight_succ_isEquivalent_of_tendsto`), and deterministic weight formulas/asymptotics for Cases 1–3.
- [StochasticNesterov.lean](Papers/arxiv_2403_04860/StochasticNesterov.lean): anchors/Lyapunov energies (`snagAnchor`, `snagLyapunovV`, `snagLyapunovW`), general thresholded `(SNAG)` engine (`snagGenIter_claim1_from`, `snagGenIter_claim2_from`, `snagGenIter_claim3_from`), and Theorem 3 (`snag_suboptimality_isBigO_and_expectation_le`, `snag_expectation_le_tsum`, `snag_summable_and_isLittleO`, `snag_ae_tendsto_toWeakSpace`).
- [StochasticRavine.lean](Papers/arxiv_2403_04860/StochasticRavine.lean): reverse weight bounds (`extrapWeight_le_two_mul_succ`, `extrapWeight_sq_sub_three_mul_le`), almost-sure boundedness (`sragIterY_ae_bdd`), and Theorem 4 (`srag_convergence_from`, `srag_ae_tendsto_toWeakSpace_from`, `srag_summable_and_isLittleO`, `srag_ae_tendsto_toWeakSpace`).
- [RavineGradientRate.lean](Papers/arxiv_2403_04860/RavineGradientRate.lean): Lemma 1 constitutive equations (`srag_constitutive_alpha_eq`, `srag_constitutive_extrapWeight_eq`), quadratic form `R(X, Y)` (`ravineGradQuadForm`, `ravineGradQuadForm_min_apply`, `ravineGradQuadForm_ge`), Note #2 counterexample (`not_forall_ravineGradQuadForm_ge_literal`), Theorem 5 (`srag_ae_summable_extrapWeight_sq_norm_gradient_sq`, variable-step `srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep`), and Remark 3 (`srag_gradient_isLittleO`).
- [SpecialRegimes.lean](Papers/arxiv_2403_04860/SpecialRegimes.lean): general linear-weight theorem (`srag_linear_extrap_rates`) and Section 5 specializations: Corollary 1 (`srag_cor_one_sub_div` and Nesterov variant `srag_cor_div_add`), Corollary 2 (`srag_cor_one_sub_div_rpow`), and Corollary 3 (`srag_cor_const`).
- [CounterexampleAndWitness.lean](Papers/arxiv_2403_04860/CounterexampleAndWitness.lean): Note #3 canonical-filtration counterexample (`exists_satisfiesK2Plus_not_summable_expectation_norm_sq`) and joint non-vacuity witness (`srag_joint_nonvacuity_witness`).

## Source Correspondence

| Source item (`main.tex`) | Formalization |
|:--- |:--- |
| Standing assumption `(H)` (lines 215–220) | `IsConvexLSmoothMin`, `IsConvexLSmoothMin.projArgmin` (`SmoothConvex.lean`) |
| Algorithm `(RAG)_{\gamma_k}` (lines 225–230) & Figure 1 (lines 254–310) | `IsRAGSeq`, `IsRAGSeqZero` (`AlgorithmEquivalence.lean`) |
| Algorithm `(NAG)_{\alpha_k}` (lines 379–385) | `IsNAGSeq` (`AlgorithmEquivalence.lean`) |
| Theorem 1 (lines 424–519) | `IsNAGSeq.isRAGSeq`, `IsRAGSeqZero.isNAGSeq`, `IsRAGSeq.isNAGSeq_shift`, `IsRAGSeq.nag_of_two_le` (`AlgorithmEquivalence.lean`) |
| Section 3.1 dynamic tuning & proximal step (lines 544–599) | `implicitDiscretization_iff_basic_eq_one`, `implicitDiscretization_iff_basic_eq_two`, `gradient_step_eq_iff_isMinOn`, `one_sub_mul_div_mul_self` (`HighResolutionODE.lean`) |
| Theorem 2 (lines 624–742) | `ravineHighResODE`, `ravineDiscreteNormOp`, `IsRAGSeq.ravineDiscreteNormOp_eq_zero`, `ravine_highResolution_ode_isBigO`, `not_isBigO_ravineDiscreteNormOp_of_literal_gamma` (`HighResolutionODE.lean`; see `## Formalization Notes`) |
| Remark 1 (lines 744–756) | `remark_ravine_viscosity_coeff` (`HighResolutionODE.lean`) |
| Stochastic `(SNAG)_{\alpha_k}` (lines 770–793), weight `t_k` & inverse (lines 795–803), canonical filtrations (lines 815–820, 1135) | `snagGenIter`, `snagIter`, `snagGenIter_zero_obj` (`AlgorithmEquivalence.lean`), `extrapWeight`, `extrapWeight_eq_one_add_mul`, `alpha_eq_extrapWeight_sub_one_div`, `snagCanonicalFiltration`, `sragCanonicalFiltration`, `sragCanonicalFiltration_eq` (`ExtrapolationDefs.lean`) |
| Definition 1 (`\ell_+(ℱ)`, `\ell^p_+(ℱ)`, `\ell^p_+`, lines 823–829) | `IsAdaptedNonnegSeq`, `IsAdaptedLpSummable`, `IsNonnegLpSummable` (`FilteredMartingale.lean`) |
| Theorem 3 (`(K_0)`–`(K_2^+)`, lines 833–1117) | `SatisfiesK0`, `SatisfiesK1`, `SatisfiesK1Plus`, `SatisfiesK2`, `SatisfiesK2Plus` (`ExtrapolationDefs.lean`), `snag_suboptimality_isBigO_and_expectation_le`, `snag_expectation_le_tsum`, `snag_summable_and_isLittleO`, `snag_ae_tendsto_toWeakSpace` (`StochasticNesterov.lean`), `exists_satisfiesK2Plus_not_summable_expectation_norm_sq` (`CounterexampleAndWitness.lean`; see `## Formalization Notes`) |
| Remark 2 (heuristic regimes & tradeoffs, lines 881–887) | Discussion of `O(1/(s_k t_k^2))` regimes from Theorem 3 (`snag_suboptimality_isBigO_and_expectation_le`, `StochasticNesterov.lean`); rigorous parameter classes in `ParameterClasses.lean` & `SpecialRegimes.lean` |
| Stochastic `(SRAG)_{\alpha_{k+1}}` (lines 1128–1135) & Theorem 4 (lines 1137–1210) | `sragState`, `sragIterY`, `sragIterW`, `srag_to_snagGenIter_succ`, `sragIterY_eq_snagExtrap` (`AlgorithmEquivalence.lean`), `srag_summable_and_isLittleO`, `srag_ae_tendsto_toWeakSpace` (`StochasticRavine.lean`) |
| Discrete velocity `v_k` (lines 1236–1240) & Lemma 1 (lines 1245–1295) | `ravineVel` (`AlgorithmEquivalence.lean`), `srag_constitutive_alpha_eq`, `srag_constitutive_extrapWeight_eq`, `srag_constitutive_extrapWeight_tiltedObj_eq` (`RavineGradientRate.lean`) |
| Theorem 5 (lines 1301–1601) & Remark 3 (lines 1603–1608) | `ravineGradQuadForm`, `ravineGradQuadForm_min_apply`, `ravineGradQuadForm_ge`, `not_forall_ravineGradQuadForm_ge_literal`, `srag_ae_summable_extrapWeight_sq_norm_gradient_sq`, `srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep`, `srag_gradient_isLittleO` (`RavineGradientRate.lean`; see `## Formalization Notes`) |
| Proposition 1 (lines 1624–1630) | `SatisfiesSpecialClass`, `SatisfiesSpecialClass.satisfiesK0`, `SatisfiesSpecialClass.extrapWeight_succ_le`, `SatisfiesSpecialClass.satisfiesK1`, `SatisfiesSpecialClass.satisfiesK1Plus` (`ParameterClasses.lean`) |
| Proposition 2 (lines 1632–1641) | `extrapWeight_succ_isEquivalent_of_tendsto_from`, `extrapWeight_succ_isEquivalent_of_tendsto` (`ParameterClasses.lean`) |
| Corollary 1 (lines 1662–1680) | `srag_linear_extrap_rates`, `srag_cor_one_sub_div`, `srag_cor_div_add` (`SpecialRegimes.lean`), `extrapWeight_one_sub_div_succ`, `extrapWeight_div_add_succ` (`ParameterClasses.lean`) |
| Corollary 2 (lines 1693–1708) | `srag_cor_one_sub_div_rpow_rates`, `srag_cor_one_sub_div_rpow` (`SpecialRegimes.lean`), `extrapWeight_isEquivalent_one_sub_div_rpow`, `sum_Icc_extrapWeight_isEquivalent_one_sub_div_rpow` (`ParameterClasses.lean`) |
| Corollary 3 (lines 1715–1727) | `srag_cor_const_rates`, `srag_cor_const` (`SpecialRegimes.lean`), `extrapWeight_const_of_one_le`, `satisfiesK1Plus_const` (`ParameterClasses.lean`) |
| Lemma 2 (lines 1756–1762) | `robbins_siegmund_ae_summable_and_tendsto` (`FilteredMartingale.lean`), proved under standard Lean axioms in `PaperLib.Probability.StochasticApproximation.RobbinsSiegmund` |
| Lemma 3 (lines 1765–1790) | `ae_summable_of_condExp_sq_sqrt_summable`, `isAdaptedLpSummable_of_condExp_sq_sqrt_summable`, `ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable` (`FilteredMartingale.lean`) |
| Lemma 4 (lines 1806–1811) | `extended_descent_le`, `IsConvexLSmoothMin.extended_descent_tiltedObj_le` (`SmoothConvex.lean`) |
