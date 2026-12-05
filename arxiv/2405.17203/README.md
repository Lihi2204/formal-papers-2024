# Multivariate Mond--Pečarić Method with Applications to Hypercomplex Function Sobolev Embedding (`arXiv:2405.17203v2`)

Lean 4 formalization of Shih-Yu Chang, *Multivariate Mond-Pecaric Method with Applications to Hypercomplex Function Sobolev Embedding* (`arXiv:2405.17203v2`, `MultivariateMP_Linear_v2.tex`), built on `Mathlib` and reusable `PaperLib` C\*-algebra and Hilbert-space operator APIs under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization adjustments identified during the formalization of Shih-Yu Chang, *Multivariate Mond-Pecaric Method with Applications to Hypercomplex Function Sobolev Embedding* (`arXiv:2405.17203v2`, `MultivariateMP_Linear_v2.tex`), together with the concrete compiling counterexamples in [`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean) and the amended formulations proved under standard Lean axioms.

Additional domain-positivity guards and proof-step clarifications:
- **Domain positivity and continuity guards**: `special_g_power` ([`Fundamental.lean`](Papers/arxiv_2405_17203/Fundamental.lean)) and `diff_power` ([`Difference.lean`](Papers/arxiv_2405_17203/Difference.lean)) include `hq_pos : 0 ≤ q ∨ ∀ x ∈ box m M, 0 < ∑ i, β i * x i`; `special_g_log` and `diff_log` include `hβ_pos : ∃ i, 0 < β i`; `ratio_power` ([`Ratio.lean`](Papers/arxiv_2405_17203/Ratio.lean)) requires `hβ_pos : 0 < ∑ i, β i * m i` (excluding `β = 0` or zero linear sums on the box); `ratio_log_pos` and `ratio_log_neg` require `hlin_pos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i`; and continuous functional calculus evaluations explicitly record `hf_cont`, `hf_deriv`, and `hg_cont`.
- **Proof-step clarifications in the preprint**:
  - In the lower-bound derivation of `thm: main 2.3` (`MultivariateMP_Linear_v2.tex`, Eqs. `eq3 LB: thm:main 2.3` and `eq5 LB: thm:main 2.3`, lines 270, 285, and 288), the preprint prints the upper affine envelope coefficients $c_i, d$ instead of $a_i, b$; `fundamental_bounds` in [`Fundamental.lean`](Papers/arxiv_2405_17203/Fundamental.lean) proves the stated lower bound (`eq LB: thm:main 2.3`) using the lower affine coefficients $a_i, b$.
  - In the proof of `thm: Sobolev Inequality for Hypercomplex Function mean` (`MultivariateMP_Linear_v2.tex`, lines 919, 928, and 935), the step comparing the $(1/p)$-power and $(1/q)$-power prints the auxiliary condition $C'_4 \lambda^{p/q} > \lambda$ and exponent $1/q$ on the ratio maximum; `sobolev_ineq_hypercomplex_mean_uniform` in [`Sobolev.lean`](Papers/arxiv_2405_17203/Sobolev.lean) proves the stated inequality via `rpow_ge_one_le_smul_of_le` ($S^{q/p} \le M_S^{q/p - 1} S$ for $q/p > 1$) with $C_4 = (K_{\max} + 1)^{1/p} M_S^{q/p - 1}$.

### 1. Omitted Commutativity Hypotheses in Multivariate Operator Inequalities

- **Source location (`arXiv:2405.17203v2`)**: `MultivariateMP_Linear_v2.tex`, `thm: main 2.3` (lines 178–206), `thm:main 2.4` (lines 303–331), `cor: special cases of g func` (lines 341–407), `thm: 2.9` (lines 421–464), `cor: 2.11-14` (lines 505–577), `thm: cor 2.15` (lines 589–619), `cor: 2.17 ext` (lines 631–703), `lma: C p/q` (lines 751–759), `thm: Sobolev Inequality for Hypercomplex Function` (lines 798–812), and `thm: Sobolev Inequality for Hypercomplex Function mean` (lines 871–897).
- **Note**: The preprint assumes only that each input operator $\bm{A}_{j_i}$ is self-adjoint with spectrum in $[m_i, M_i]$, omitting pairwise commutativity of the evaluation tuple $(\bm{A}_{j_1}, \ldots, \bm{A}_{j_n})$ and of the averaged operators $\bm{B}_i = \sum w \Phi(\bm{A}_{j_i})$. Without commutativity, multivariate continuous functional calculus $f(\bm{A}_{j_1},\ldots,\bm{A}_{j_n})$ and $g(\bm{B}_1,\ldots,\bm{B}_n)$ is not canonically defined via Gelfand theory, and even when $f$ is linear and $g(x) = (\sum \beta_i x_i)^q$ (so every operator expression is unambiguously defined by linearity and single-operator functional calculus), the ratio, fundamental, and difference bounds fail for non-commuting positive operators.
- **Counterexamples**:
  - `Papers.arxiv_2405_17203.counterexample_ratio_noncommuting` ([`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean)): on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) with $n=2$, $k_1 = k_2 = 1$, $\Phi = \mathrm{id}$, $B_1 = \mathrm{diag}(1, 9)$, $B_2 = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ (both with spectrum in $[1, 9]$), $f(x) = x_0 + 4 x_1$, and $g(x) = (x_0 + x_1)^2$, one has $\min_{[1,9]^2} (f/g) = 13/100$, yet $\langle (B_1 + 4 B_2 - \frac{13}{100}(B_1+B_2)^2)v, v \rangle = -1212/25 < 0$ at $v = (-3, 8)$, giving a counterexample to the lower bounds of `thm: 2.9` Part (I) and `cor: 2.11-14` Part (I).
  - `Papers.arxiv_2405_17203.counterexample_diff_noncommuting` ([`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean)): on $\mathbb{C}^2$ with $B_1 = \mathrm{diag}(1, 26)$ (spectrum in $[1, 26]$), $B_2 = \begin{pmatrix} 35 & 30 \\ 30 & 35 \end{pmatrix}$ (spectrum in $[5, 65]$), $f(x) = x_0/20 + x_1/10$, and $g(x) = (x_0 + x_1)^{1/2}$, $(B_1+B_2)^{1/2} = \frac{1}{13}\begin{pmatrix} 72 & 30 \\ 30 & 97 \end{pmatrix}$ and $\max_{[1,26]\times[5,65]} (f - g) \le -39/25 < -8997/5785$, while the Rayleigh quotient of $f(B_1,B_2) - (B_1+B_2)^{1/2}$ at $v = (-16, -10)$ equals $-8997/5785$. This refutes the upper bounds of `thm: main 2.3` ($F(u,v)=u-v$), `thm:main 2.4` ($\alpha = 1$), `cor: special cases of g func` Part (I) ($q=1/2$), and `thm: cor 2.15`.
- **Formalization**: Explicit pairwise commutativity hypotheses `hA_comm` (on each tuple $j$, starting in `avgEval_bounds`) and `hB_comm` (on `avgOp A Φ w`) are included in [`Defs.lean`](Papers/arxiv_2405_17203/Defs.lean), [`Fundamental.lean`](Papers/arxiv_2405_17203/Fundamental.lean), [`Ratio.lean`](Papers/arxiv_2405_17203/Ratio.lean), [`Difference.lean`](Papers/arxiv_2405_17203/Difference.lean), and [`Sobolev.lean`](Papers/arxiv_2405_17203/Sobolev.lean).

### 2. Dependence of Sobolev and Comparison Constants on `f` and `h`

- **Source location (`arXiv:2405.17203v2`)**: `MultivariateMP_Linear_v2.tex`, `thm: Sobolev Inequality for Hypercomplex Function` (line 809: *"where $C_1$ is a constant indepedent of the function $f(x_1,x_2,\ldots,x_n)$"*), plus the post-lemma remarks after `lma: C p/q` (line 773, claiming $C_2$ depends only on $p, q$) and `lma: C p q` (line 795, claiming $C_3$ depends only on $p, q$).
- **Note**: None of the constants $C_1$, $C_2$, $C_3$ can be chosen independently of $f$ (or $h$): adding a large positive constant $C$ to $f$ leaves $|f'(x)|$ unchanged while increasing $|f(x)|^p$ arbitrarily, and scaling $h$ arbitrarily changes $h^{(p-q)/q}$.
- **Counterexamples**:
  - `Papers.arxiv_2405_17203.counterexample_sobolev_constant_depends_on_f` ([`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean)): on $\mathbb{C}^1$ (`EuclideanSpace ℂ (Fin 1)`) with $m = 3$, $p = 2$, $q = 6$, domain $[1, 2]$, $A = I$, and $f_C(x) = x_0 + C$ ($C > 0$), one has $|f'_C(x)| = 1 > 0$ everywhere, yet $(|f_C(A)|^2)^{1/2} = (1 + C)I \not\le C I = C (|f'_C(A)|^6)^{1/6}$.
  - `Papers.arxiv_2405_17203.counterexample_lemma_c2_depends_on_h` and `Papers.arxiv_2405_17203.counterexample_lemma_c3_depends_on_f` ([`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean)): disprove the $h$-independence claim for $C_2$ and $f$-independence claim for $C_3$ via $h(x) = t^3$ and $f_C(x) = x_0 + C$.
- **Formalization**: `sobolev_ineq_hypercomplex_uniform` and `sobolev_ineq_hypercomplex` in [`Sobolev.lean`](Papers/arxiv_2405_17203/Sobolev.lean) prove existence of $C_1 > 0$ depending on $(f, m_b, M_b, p, q)$ and uniform over all admissible operator arrays $A$, positive maps $\Phi$, and probability weights $w$.

### 3. Extraneous Scalar Factor `x_i` in Corollary 2.17 (Difference Kind)

- **Source location (`arXiv:2405.17203v2`)**: `MultivariateMP_Linear_v2.tex`, `cor: 2.17 ext`, Equations (`eq x q UB: cor: 2.17 ext`)–(`eq exp x LB: cor: 2.17 ext`) (lines 645, 655, 665, 675, 687, and 697).
- **Note**: Each operator inequality in Parts (I), (II), and (III) includes an unbound scalar factor $x_i$ inside the operator sum $\sum_{i=1}^n \beta_i x_i \sum w_{j_1}\cdots w_{j_n}\Phi_{j_1,\ldots,j_n}(\bm{A}_{j_i})$, which neither matches the scalar expressions $\sum_{i=1}^n \beta_i x_i$ in the right-hand extrema nor holds as stated.
- **Counterexample**:
  - `Papers.arxiv_2405_17203.counterexample_cor3_extraneous_x` ([`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean)): on $\mathbb{C}^1$ with $n = 1$, $[m_0, M_0] = [1, 2]$, $A = I$, $\beta_0 = 1$, $f(x) = x_0$, and $x_0 = 2 \in [1, 2]$, the literal lower bounds fail across all three parts: $1 - 2^2 = -3 < -2$ (Part I, $q=2$), $1 - \log 2 < 1$ (Part II), and $1 - e^2 < 2 - e^2$ (Part III).
- **Formalization**: `diff_power`, `diff_log`, and `diff_exp` in [`Difference.lean`](Papers/arxiv_2405_17203/Difference.lean) omit the extraneous $x_i$ factor inside the operator argument (alongside domain-positivity guards `hq_pos` and `hβ_pos`), matching the $\alpha = 1$ specialization of `thm: cor 2.15`.

## Source & Attribution

- **Title**: *Multivariate Mond-Pecaric Method with Applications to Hypercomplex Function Sobolev Embedding*
- **Author(s)**: Shih-Yu Chang
- **Copyright**: Copyright © 2024 Shih-Yu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17203 (`arXiv:2405.17203v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, witness, and counterexample in `Papers/arxiv_2405_17203/` is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or external axiomatized pillars.
- **Explicit hypotheses and source repairs**: Compared to the informal preprint, the formalization incorporates three mathematical repairs backed by explicit counterexamples in [`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean) and documented in `## Formalization Notes`:
  1. Pairwise commutativity hypotheses (`hA_comm` for each multi-index evaluation tuple `(A_{1,j₁}, ..., A_{n,jₙ})` and `hB_comm` for the averaged operators `avgOp A Φ w`) so multivariate functional calculus and operator inequalities hold;
  2. Allowing the Sobolev constant `C₁` (and comparison constants `C₂`, `C₃`) in Section 5 to depend on `f` (and `h`) rather than only `(p, q)` (while remaining uniform over all operator arrays `A`, positive maps `Φ`, and probability weights `w`);
  3. Omitting the extraneous scalar variable `x_i` inside the operator sum of Corollary 2.17 (difference kind) and adding domain-positivity guards (`0 ≤ q ∨ ∀ x ∈ box m M, 0 < ∑ βᵢ xᵢ`, `0 < ∑ βᵢ mᵢ`, `∃ i, 0 < βᵢ`) and continuity hypotheses (`hf_cont`, `hf_deriv`, `hg_cont`) needed for continuous functional calculus.
- In Theorem 2.3 (`fundamental_bounds`), the bivariate operation `F` is modeled by an operator-monotone map `F_op : B(K) → B(K) → B(K)` alongside a scalar function `F : ℝ → ℝ → ℝ` satisfying commuting functional-calculus compatibility (`hF_compat_hi`, `hF_compat_lo`) at the affine envelope elements; subsequent theorems instantiate `F_op` concretely as `u - α • v` or conjugate directly with `(jointCfc g B)^{±1/2}`.

## Module Map

- [`Papers/arxiv-2405.17203.lean`](Papers/arxiv_2405_17203/): top-level umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2405_17203/Defs.lean): normalized positive linear maps (`IsNormalizedPosMap`), Kraus map example, hyperrectangular `box` and exact extrema (`boxMax`, `boxMin`), product probability weights (`IsProbVec`, `prodWeight`), averaged operators (`avgOp`, `avgEval`), commuting joint-functional-calculus bridges (`rpow_jointCfc_linear_sum`, `cfcLog_jointCfc_linear_sum`, `exp_jointCfc_linear_sum`), and hypercomplex derivatives (`partialDeriv`, `gradNorm`, `opAbsDeriv`).
- [`Fundamental.lean`](Papers/arxiv_2405_17203/Fundamental.lean): Theorem 2.3 (`fundamental_bounds`), Theorem 2.4 (`fundamental_linear_diff`), Corollary 2.5 (`special_g_power`, `special_g_log`, `special_g_exp`), and `fundamental_nonvacuity_witness`.
- [`Ratio.lean`](Papers/arxiv_2405_17203/Ratio.lean): Theorem 2.9 (`ratio_pos`, `ratio_neg`), Corollaries 2.11--2.14 (`ratio_power`, `ratio_log_pos`, `ratio_log_neg`, `ratio_exp`), and non-vacuity witnesses (`ratio_nonvacuity_witness`, `ratio_cor_nonvacuity_witness`).
- [`Difference.lean`](Papers/arxiv_2405_17203/Difference.lean): Theorem 2.15 (`diff_bound`), corrected Corollary 2.17 (`diff_power`, `diff_log`, `diff_exp`), and `diff_nonvacuity_witness`.
- [`Sobolev.lean`](Papers/arxiv_2405_17203/Sobolev.lean): Lemmas `lma: C p/q` (`lemma_C_p_div_q`) and `lma: C p q` (`lemma_C_p_q`, `lemma_C_p_q_box`), hypercomplex Sobolev inequalities (`sobolev_ineq_hypercomplex_uniform`, `sobolev_ineq_hypercomplex`, `sobolev_ineq_hypercomplex_mean_uniform`, `sobolev_ineq_hypercomplex_mean`), function spaces (`lebesgueSpaceLp`, `sobolevSpaceW1q`, `sobolevMeanSpaceW1q`), embeddings (`sobolev_embedding_W1q_subset_Lp`, `sobolev_mean_operator_bound`, `sobolev_embedding_mean_W1q_subset_Lp`), and `sobolev_nonvacuity_witness`.
- [`Counterexamples.lean`](Papers/arxiv_2405_17203/Counterexamples.lean): formal counterexamples on `EuclideanSpace ℂ (Fin 2)` and `EuclideanSpace ℂ (Fin 1)` witnessing all three formalization notes (`counterexample_ratio_noncommuting`, `counterexample_diff_noncommuting`, `counterexample_sobolev_constant_depends_on_f`, `counterexample_lemma_c2_depends_on_h`, `counterexample_lemma_c3_depends_on_f`, `counterexample_cor3_extraneous_x`).

Supporting reusable carriers imported from `PaperLib`:
- `PaperLib.Analysis.CStarAlgebra.PositiveMapBounds` (`PositiveLinearMap.{weightedSum_isSelfAdjoint, weightedSum_loewner_interval, krausMap}`)
- `PaperLib.Analysis.CStarAlgebra.JointFunctionalCalculus` (`CStarAlgebra.{jointSpectrum, jointCfc, ...}`)
- `PaperLib.Analysis.InnerProductSpace.PositivePerturbation` (`ContinuousLinearMap.{invSqrt, smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc, ...}`)

## Paper-to-Lean Correspondence

| Paper label / item | Lean declaration(s) (`Papers.arxiv_2405_17203.*`) |
|:--- |:--- |
| Definition 1 (`def: normalized positive linear map`) | `IsNormalizedPosMap`, `IsNormalizedPosMap.toPositiveLinearMap`, `isNormalizedPosMap_iff_positiveLinearMap` |
| Kraus map example (Sec. 2) | `isNormalizedPosMap_krausMap` |
| Theorem 1 (`thm: main 2.3`) | `fundamental_bounds`, `fundamental_nonvacuity_witness` |
| Theorem 2 (`thm:main 2.4`) | `fundamental_linear_diff` |
| Corollary 1 (`cor: special cases of g func`, I--III) | `special_g_power`, `special_g_log`, `special_g_exp` |
| Theorem 3 (`thm: 2.9`, Parts I & II) | `ratio_pos`, `ratio_neg`, `ratio_nonvacuity_witness` |
| Corollary 2 (`cor: 2.11-14`, Parts I, II, II', III) | `ratio_power`, `ratio_log_pos`, `ratio_log_neg`, `ratio_exp`, `ratio_cor_nonvacuity_witness` |
| Theorem 4 (`thm: cor 2.15`) | `diff_bound`, `diff_nonvacuity_witness` |
| Corollary 3 (`cor: 2.17 ext`, Parts I--III) | `diff_power`, `diff_log`, `diff_exp` |
| Lemma 1 (`lma: C p/q`) | `lemma_C_p_div_q`, `jointSpectrum_subset_pi_spectrum` |
| Lemma 2 (`lma: C p q`) | `lemma_C_p_q`, `lemma_C_p_q_box` |
| Theorem 5 (`thm: Sobolev Inequality for Hypercomplex Function`) & `W^{1,q}_Φ ⊂ L^p_Φ` | `sobolev_ineq_hypercomplex_uniform`, `sobolev_ineq_hypercomplex`, `lebesgueSpaceLp`, `sobolevSpaceW1q`, `sobolev_embedding_W1q_subset_Lp` |
| Theorem 6 (`thm: Sobolev Inequality for Hypercomplex Function mean`) & `\bar{W}^{1,q}_Φ ⊂ L^p_Φ` | `sobolev_ineq_hypercomplex_mean_uniform`, `sobolev_ineq_hypercomplex_mean`, `sobolevMeanSpaceW1q`, `sobolev_mean_operator_bound`, `sobolev_embedding_mean_W1q_subset_Lp`, `sobolev_nonvacuity_witness` |
